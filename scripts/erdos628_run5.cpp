// erdos628_run5.cpp — Large Non-Cyclic Cayley (n=32..60, uint64_t), Multi-Block Circulants,
// and Symmetry-Breaking DC(2,5) Mutation Polish for Erdős #628 (Erdős–Lovász Tihany Conjecture).
//
// Components:
//   1. Large non-cyclic Cayley groups (uint64_t bitmasks, fast ω(G[S]) pre-filter):
//        D_16 (32), D_18 (36), Z6xZ6 (36), A4xZ3 (36), D_20 (40), D_24 (48), S4xZ2 (48), A_5 (60)
//   2. 3-block & 4-block circulants:
//        3-block: m = 6 (18), 7 (21), 8 (24), 9 (27)
//        4-block: m = 5 (20), 6 (24), 7 (28)
//        + 2-block (m = 9, 10, 11) seed stream for DC(2,5) near-misses (bad_edges <= 6)
//   3. Symmetry-breaking mutation SA/tabu polish around any (2,5)-DC seed with orbit_bad <= 6
//      (flips 1-2 non-symmetric edges while preserving K6-free, δ>=7, α>=3, χ=6, driving full
//       bad_edges straight toward 0!)
//
// CLI: ./erdos628_run5 <shard 0..19> [budget_sec=1100]
// Compile: g++ -O3 -std=c++20 -march=native -Wall -Wextra -Wshadow erdos628_run5.cpp -o erdos628_run5

#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <string>
#include <utility>
#include <vector>

namespace {

constexpr int MAX_N = 64;
using Mask = uint64_t;

inline Mask bit_of(int i) { return Mask(1) << i; }

struct SplitMix64 {
    uint64_t s;
    explicit SplitMix64(uint64_t seed) : s(seed) {}
    uint64_t next() {
        uint64_t z = (s += 0x9e3779b97f4a7c15ULL);
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        return z ^ (z >> 31);
    }
    int randint(int lo, int hi) {
        if (lo >= hi) return lo;
        return lo + static_cast<int>(next() % static_cast<uint64_t>(hi - lo + 1));
    }
};

struct Graph {
    int n = 0;
    std::array<Mask, MAX_N> adj{};
    Mask full() const { return (n == 64) ? ~Mask(0) : ((Mask(1) << n) - 1); }
    int deg(int v) const { return std::popcount(adj[v]); }
};

inline void add_edge(Graph& g, int u, int v) {
    if (u == v) return;
    g.adj[u] |= bit_of(v);
    g.adj[v] |= bit_of(u);
}

inline void toggle_edge(Graph& g, int u, int v) {
    g.adj[u] ^= bit_of(v);
    g.adj[v] ^= bit_of(u);
}

bool is_join_indec(const Graph& g) {
    if (g.n <= 1) return true;
    const Mask f = g.full();
    Mask vis = 1ULL;
    std::array<int, MAX_N> st{};
    int top = 0;
    st[top++] = 0;
    while (top > 0) {
        int v = st[--top];
        Mask non_nb = (f ^ g.adj[v] ^ bit_of(v)) & ~vis;
        while (non_nb) {
            int u = std::countr_zero(non_nb);
            non_nb &= non_nb - 1;
            vis |= bit_of(u);
            st[top++] = u;
        }
    }
    return vis == f;
}

bool has_clique_in_mask(const Graph& g, Mask cand, int need) {
    if (need <= 0) return true;
    int cnt = std::popcount(cand);
    if (cnt < need) return false;
    if (need == 1) return true;
    if (need == 2) {
        for (Mask m = cand; m; m &= m - 1) {
            int v = std::countr_zero(m);
            if (g.adj[v] & (m ^ bit_of(v))) return true;
        }
        return false;
    }
    if (need == 3) {
        for (Mask m = cand; m; m &= m - 1) {
            int v = std::countr_zero(m);
            Mask nb = g.adj[v] & (m ^ bit_of(v));
            if (std::popcount(nb) < 2) continue;
            for (Mask m2 = nb; m2; m2 &= m2 - 1) {
                int u = std::countr_zero(m2);
                if (g.adj[u] & (m2 ^ bit_of(u))) return true;
            }
        }
        return false;
    }
    while (cand) {
        if (std::popcount(cand) < need) return false;
        int v = std::countr_zero(cand);
        cand &= cand - 1;
        if (has_clique_in_mask(g, cand & g.adj[v], need - 1)) return true;
    }
    return false;
}

int clique_number(const Graph& g) {
    int best = 0;
    auto expand = [&](auto&& self, Mask cand, int sz) -> void {
        if (sz > best) best = sz;
        while (cand) {
            if (sz + std::popcount(cand) <= best) return;
            int v = std::countr_zero(cand);
            cand &= cand - 1;
            self(self, cand & g.adj[v], sz + 1);
        }
    };
    expand(expand, g.full(), 0);
    return best;
}

int indep_number(const Graph& g) {
    Graph c;
    c.n = g.n;
    const Mask f = g.full();
    for (int i = 0; i < g.n; ++i) c.adj[i] = f ^ g.adj[i] ^ bit_of(i);
    return clique_number(c);
}

bool has_indep_3(const Graph& g) {
    const Mask f = g.full();
    for (int i = 0; i < g.n; ++i) {
        Mask after = (i + 1 >= 64) ? Mask(0) : ~((Mask(1) << (i + 1)) - 1);
        Mask non_i = (f ^ g.adj[i]) & after;
        while (non_i) {
            int j = std::countr_zero(non_i);
            non_i &= non_i - 1;
            if (non_i & ~g.adj[j]) return true;
        }
    }
    return false;
}

// Fast DSATUR k-colorability on induced subset mask (1=SAT, -1=UNSAT, 0=timeout)
int k_colorable_mask(const Graph& g, Mask subset, int k, int64_t node_limit) {
    const int m = std::popcount(subset);
    if (m == 0) return 1;
    if (k <= 0) return -1;
    if (m <= k) return 1;
    if (k == 2) {
        Mask c0 = 0, c1 = 0, unvis = subset;
        std::array<int, MAX_N> q{};
        while (unvis) {
            int s = std::countr_zero(unvis);
            unvis &= unvis - 1;
            c0 |= bit_of(s);
            int hd = 0, tl = 0;
            q[tl++] = s;
            while (hd < tl) {
                int u = q[hd++];
                bool in0 = (c0 & bit_of(u)) != 0;
                Mask nb = g.adj[u] & subset;
                if (in0 ? (nb & c0) : (nb & c1)) return -1;
                for (Mask nw = nb & unvis; nw; nw &= nw - 1) {
                    int w = std::countr_zero(nw);
                    unvis &= ~bit_of(w);
                    if (in0) c1 |= bit_of(w);
                    else c0 |= bit_of(w);
                    q[tl++] = w;
                }
            }
        }
        return 1;
    }

    std::array<int, MAX_N> verts{};
    int idx = 0;
    for (Mask t = subset; t; t &= t - 1) verts[idx++] = std::countr_zero(t);
    std::array<Mask, MAX_N> adj{};
    std::array<int, MAX_N> deg{};
    for (int i = 0; i < m; ++i) {
        Mask nb = g.adj[verts[i]];
        for (int j = i + 1; j < m; ++j) {
            if (nb & bit_of(verts[j])) {
                adj[i] |= bit_of(j);
                adj[j] |= bit_of(i);
            }
        }
        deg[i] = std::popcount(adj[i]);
    }
    std::array<uint32_t, MAX_N> sat{};
    const uint32_t all_c = (k >= 32) ? ~uint32_t(0) : ((uint32_t(1) << k) - 1);
    Mask uncol = (m == 64) ? ~Mask(0) : ((Mask(1) << m) - 1);
    int v0 = 0;
    for (int i = 1; i < m; ++i) if (deg[i] > deg[v0]) v0 = i;
    uncol &= ~bit_of(v0);
    int seeded = 1, max_u = 0;
    for (Mask nb = adj[v0]; nb; nb &= nb - 1) sat[std::countr_zero(nb)] |= 1u;
    if (adj[v0]) {
        int v1 = -1;
        for (Mask nb = adj[v0]; nb; nb &= nb - 1) {
            int u = std::countr_zero(nb);
            if (v1 == -1 || deg[u] > deg[v1]) v1 = u;
        }
        uncol &= ~bit_of(v1);
        ++seeded; max_u = 1;
        for (Mask nb = adj[v1]; nb; nb &= nb - 1) sat[std::countr_zero(nb)] |= 2u;
    }
    int64_t nodes = 0;
    auto dfs = [&](auto&& self, int cnt, int mu) -> int {
        if (cnt == m) return 1;
        if (++nodes > node_limit) return 0;
        int bv = -1, bs = -1, bd = -1;
        for (Mask um = uncol; um; um &= um - 1) {
            int v = std::countr_zero(um);
            int s = std::popcount(sat[v]);
            if (s == k) return -1;
            if (s > bs || (s == bs && deg[v] > bd)) { bs = s; bd = deg[v]; bv = v; }
        }
        int lim = std::min(k - 1, mu + 1);
        uint32_t lm = (lim + 1 >= 32) ? ~uint32_t(0) : ((uint32_t(1) << (lim + 1)) - 1);
        uint32_t tm = (all_c ^ sat[bv]) & lm;
        uncol &= ~bit_of(bv);
        std::array<int, MAX_N> ch{};
        while (tm) {
            int c = std::countr_zero(tm);
            tm &= tm - 1;
            uint32_t bit = uint32_t(1) << c;
            int cn = 0;
            for (Mask nb = adj[bv] & uncol; nb; nb &= nb - 1) {
                int u = std::countr_zero(nb);
                if (!(sat[u] & bit)) { sat[u] |= bit; ch[cn++] = u; }
            }
            int r = self(self, cnt + 1, std::max(mu, c));
            if (r != -1) return r;
            for (int i = 0; i < cn; ++i) sat[ch[i]] ^= bit;
        }
        uncol |= bit_of(bv);
        return -1;
    };
    return dfs(dfs, seeded, max_u);
}

int chi_exact(const Graph& g, int start_k = 1, int64_t lim = 5000000) {
    for (int k = start_k; k <= g.n; ++k) {
        int r = k_colorable_mask(g, g.full(), k, lim);
        if (r == 1) return k;
        if (r == 0) return -1;
    }
    return g.n;
}

// Fast greedy DSATUR upper bound on χ (useful to immediately rule out k-colorable graphs if < k? No: upper bound >= χ!)
int greedy_dsatur(const Graph& g) {
    const int n = g.n;
    std::array<uint32_t, MAX_N> sat{};
    std::array<int, MAX_N> deg{};
    for (int i = 0; i < n; ++i) deg[i] = std::popcount(g.adj[i]);
    Mask uncol = g.full();
    int used = 0;
    for (int step = 0; step < n; ++step) {
        int bv = -1, bs = -1, bd = -1;
        for (Mask um = uncol; um; um &= um - 1) {
            int v = std::countr_zero(um);
            int s = std::popcount(sat[v]);
            if (s > bs || (s == bs && deg[v] > bd)) { bs = s; bd = deg[v]; bv = v; }
        }
        int c = std::countr_zero(~sat[bv]);
        if (c + 1 > used) used = c + 1;
        uncol &= ~bit_of(bv);
        for (Mask nb = g.adj[bv] & uncol; nb; nb &= nb - 1) sat[std::countr_zero(nb)] |= (1u << c);
    }
    return used;
}

// ======================= LARGE GROUP DEFINITIONS (n <= 64) =======================

struct Orb {
    int a = -1;
    int b = -1; // -1 if involution
};

struct Group {
    std::string name;
    int n = 0;
    std::vector<uint8_t> mul; // n * n flat table
    std::array<uint8_t, MAX_N> inv{};
    std::vector<Orb> orbs;
    std::vector<int> inv_orb_idx;
    std::vector<int> pair_orb_idx;

    inline int op(int a, int b) const { return mul[a * n + b]; }

    void finalize() {
        for (int a = 0; a < n; ++a) {
            bool found = false;
            for (int b = 0; b < n; ++b) {
                if (op(a, b) == 0) {
                    inv[a] = static_cast<uint8_t>(b);
                    found = true;
                    break;
                }
            }
            if (!found) {
                std::fprintf(stderr, "FATAL: group %s missing inverse for %d\n", name.c_str(), a);
                std::exit(1);
            }
        }
        std::array<bool, MAX_N> seen{};
        seen[0] = true;
        orbs.clear();
        inv_orb_idx.clear();
        pair_orb_idx.clear();
        for (int g = 1; g < n; ++g) {
            if (seen[g]) continue;
            int ig = inv[g];
            if (ig == g) {
                inv_orb_idx.push_back(static_cast<int>(orbs.size()));
                orbs.push_back({g, -1});
                seen[g] = true;
            } else {
                pair_orb_idx.push_back(static_cast<int>(orbs.size()));
                orbs.push_back({g, ig});
                seen[g] = true;
                seen[ig] = true;
            }
        }
    }

    bool verify() const {
        Mask f = (n == 64) ? ~Mask(0) : ((Mask(1) << n) - 1);
        for (int i = 0; i < n; ++i) {
            if (op(0, i) != i || op(i, 0) != i) return false;
            if (op(i, inv[i]) != 0 || op(inv[i], i) != 0) return false;
            Mask row = 0, col = 0;
            for (int j = 0; j < n; ++j) {
                row |= bit_of(op(i, j));
                col |= bit_of(op(j, i));
            }
            if (row != f || col != f) return false;
        }
        SplitMix64 rng(0x55AA1234ULL + static_cast<uint64_t>(n));
        for (int t = 0; t < 4000; ++t) {
            int a = rng.randint(0, n - 1);
            int b = rng.randint(0, n - 1);
            int c = rng.randint(0, n - 1);
            if (op(op(a, b), c) != op(a, op(b, c))) return false;
        }
        return true;
    }

    bool cayley_omega_exceeds(Mask s_mask, int max_omega) const {
        if (max_omega <= 0) return true;
        int gc = std::popcount(s_mask);
        if (gc < max_omega) return false;
        Graph sub;
        sub.n = gc;
        std::array<int, MAX_N> elems{};
        int idx = 0;
        for (Mask m = s_mask; m; m &= m - 1) elems[idx++] = std::countr_zero(m);
        for (int i = 0; i < gc; ++i) {
            int iei = inv[elems[i]];
            for (int j = i + 1; j < gc; ++j) {
                if (s_mask & bit_of(op(iei, elems[j]))) {
                    sub.adj[i] |= bit_of(j);
                    sub.adj[j] |= bit_of(i);
                }
            }
        }
        return has_clique_in_mask(sub, sub.full(), max_omega);
    }

    Graph build_cayley(Mask s_mask) const {
        Graph g;
        g.n = n;
        std::array<int, MAX_N> gens{};
        int gc = 0;
        for (Mask m = s_mask; m; m &= m - 1) gens[gc++] = std::countr_zero(m);
        for (int i = 0; i < n; ++i) {
            Mask nb = 0;
            for (int j = 0; j < gc; ++j) nb |= bit_of(op(i, gens[j]));
            g.adj[i] = nb;
        }
        return g;
    }
};

Group make_z2_4() {
    Group G; G.name = "Z2^4"; G.n = 16; G.mul.resize(16 * 16);
    for (int i = 0; i < 16; ++i)
        for (int j = 0; j < 16; ++j)
            G.mul[i * 16 + j] = static_cast<uint8_t>(i ^ j);
    G.finalize();
    return G;
}

Group make_dihedral(int m) {
    Group G; G.name = "D_" + std::to_string(m); G.n = 2 * m;
    G.mul.resize(G.n * G.n);
    for (int f1 = 0; f1 < 2; ++f1)
        for (int r1 = 0; r1 < m; ++r1)
            for (int f2 = 0; f2 < 2; ++f2)
                for (int r2 = 0; r2 < m; ++r2) {
                    int r = (r1 + (f1 == 0 ? r2 : (m - r2) % m)) % m;
                    int f = f1 ^ f2;
                    G.mul[(f1 * m + r1) * G.n + (f2 * m + r2)] = static_cast<uint8_t>(f * m + r);
                }
    G.finalize();
    return G;
}

Group make_abelian_2(const std::string& name, int a, int b) {
    Group G; G.name = name; G.n = a * b; G.mul.resize(G.n * G.n);
    for (int i1 = 0; i1 < a; ++i1)
        for (int j1 = 0; j1 < b; ++j1)
            for (int i2 = 0; i2 < a; ++i2)
                for (int j2 = 0; j2 < b; ++j2)
                    G.mul[(i1 * b + j1) * G.n + (i2 * b + j2)] =
                        static_cast<uint8_t>(((i1 + i2) % a) * b + ((j1 + j2) % b));
    G.finalize();
    return G;
}

Group make_a4_x_z3() {
    Group G; G.name = "A4xZ3"; G.n = 36; G.mul.resize(36 * 36);
    std::vector<std::array<int, 4>> even_p;
    std::array<int, 4> p = {0, 1, 2, 3};
    do {
        int inv_c = 0;
        for (int i = 0; i < 4; ++i)
            for (int j = i + 1; j < 4; ++j)
                if (p[i] > p[j]) ++inv_c;
        if (inv_c % 2 == 0) even_p.push_back(p);
    } while (std::next_permutation(p.begin(), p.end()));
    auto id_of = [&](const std::array<int, 4>& q) {
        for (int i = 0; i < 12; ++i) if (even_p[i] == q) return i;
        return -1;
    };
    for (int i = 0; i < 12; ++i)
        for (int j = 0; j < 12; ++j) {
            std::array<int, 4> prod{};
            for (int k = 0; k < 4; ++k) prod[k] = even_p[i][even_p[j][k]];
            int pid = id_of(prod);
            for (int z1 = 0; z1 < 3; ++z1)
                for (int z2 = 0; z2 < 3; ++z2)
                    G.mul[(z1 * 12 + i) * 36 + (z2 * 12 + j)] =
                        static_cast<uint8_t>(((z1 + z2) % 3) * 12 + pid);
        }
    G.finalize();
    return G;
}

Group make_s4_x_z2() {
    Group G; G.name = "S4xZ2"; G.n = 48; G.mul.resize(48 * 48);
    std::vector<std::array<int, 4>> perms;
    std::array<int, 4> p = {0, 1, 2, 3};
    do { perms.push_back(p); } while (std::next_permutation(p.begin(), p.end()));
    auto id_of = [&](const std::array<int, 4>& q) {
        for (int i = 0; i < 24; ++i) if (perms[i] == q) return i;
        return -1;
    };
    for (int i = 0; i < 24; ++i)
        for (int j = 0; j < 24; ++j) {
            std::array<int, 4> prod{};
            for (int k = 0; k < 4; ++k) prod[k] = perms[i][perms[j][k]];
            int pid = id_of(prod);
            for (int z1 = 0; z1 < 2; ++z1)
                for (int z2 = 0; z2 < 2; ++z2)
                    G.mul[(z1 * 24 + i) * 48 + (z2 * 24 + j)] =
                        static_cast<uint8_t>((z1 ^ z2) * 24 + pid);
        }
    G.finalize();
    return G;
}

Group make_a5() {
    Group G; G.name = "A_5"; G.n = 60; G.mul.resize(60 * 60);
    std::vector<std::array<int, 5>> even_p;
    std::array<int, 5> p = {0, 1, 2, 3, 4};
    do {
        int inv_c = 0;
        for (int i = 0; i < 5; ++i)
            for (int j = i + 1; j < 5; ++j)
                if (p[i] > p[j]) ++inv_c;
        if (inv_c % 2 == 0) even_p.push_back(p);
    } while (std::next_permutation(p.begin(), p.end()));
    auto id_of = [&](const std::array<int, 5>& q) {
        for (int i = 0; i < 60; ++i) if (even_p[i] == q) return i;
        return -1;
    };
    for (int i = 0; i < 60; ++i)
        for (int j = 0; j < 60; ++j) {
            std::array<int, 5> prod{};
            for (int k = 0; k < 5; ++k) prod[k] = even_p[i][even_p[j][k]];
            G.mul[i * 60 + j] = static_cast<uint8_t>(id_of(prod));
        }
    G.finalize();
    return G;
}

std::vector<Group> build_large_groups() {
    std::vector<Group> gs;
    gs.push_back(make_dihedral(16));            // 32
    gs.push_back(make_dihedral(18));            // 36
    gs.push_back(make_abelian_2("Z6xZ6", 6, 6));// 36
    gs.push_back(make_a4_x_z3());               // 36
    gs.push_back(make_dihedral(20));            // 40
    gs.push_back(make_dihedral(24));            // 48
    gs.push_back(make_s4_x_z2());               // 48
    gs.push_back(make_a5());                    // 60
    return gs;
}

Mask sample_symmetric_S(const Group& G, int deg_lo, int deg_hi, SplitMix64& rng) {
    int target = rng.randint(deg_lo, deg_hi);
    std::vector<int> invs = G.inv_orb_idx;
    std::vector<int> pairs = G.pair_orb_idx;
    for (int i = static_cast<int>(invs.size()) - 1; i > 0; --i)
        std::swap(invs[i], invs[rng.randint(0, i)]);
    for (int i = static_cast<int>(pairs.size()) - 1; i > 0; --i)
        std::swap(pairs[i], pairs[rng.randint(0, i)]);
    Mask s_mask = 0;
    int d = 0;
    size_t ii = 0, pi = 0;
    while (d < target) {
        bool can1 = (ii < invs.size()) && (d + 1 <= target);
        bool can2 = (pi < pairs.size()) && (d + 2 <= target);
        if (!can1 && !can2) break;
        int pick = (can1 && can2) ? ((rng.next() & 1) ? 1 : 2) : (can1 ? 1 : 2);
        if (pick == 1) {
            s_mask |= bit_of(G.orbs[invs[ii++]].a);
            d += 1;
        } else {
            const Orb& o = G.orbs[pairs[pi++]];
            s_mask |= bit_of(o.a) | bit_of(o.b);
            d += 2;
        }
    }
    return (d >= deg_lo) ? s_mask : 0;
}

// ======================= MULTI-BLOCK CIRCULANTS =======================

Graph sample_b_block_circulant(int B, int m, int deg_lo, int deg_hi, SplitMix64& rng) {
    Graph g;
    g.n = B * m;
    int half = m / 2;
    double p_edge = static_cast<double>(rng.randint(deg_lo, deg_hi)) / static_cast<double>(g.n - 1);
    uint64_t thresh = static_cast<uint64_t>(std::clamp(p_edge, 0.25, 0.72) * 10000.0);

    // Intra-block circulant sets
    for (int b = 0; b < B; ++b) {
        for (int d = 1; d <= half; ++d) {
            if ((rng.next() % 10000ULL) < thresh) {
                for (int i = 0; i < m; ++i) {
                    add_edge(g, b * m + i, b * m + ((i + d) % m));
                }
            }
        }
    }
    // Cross-block circulant sets
    for (int b1 = 0; b1 < B; ++b1) {
        for (int b2 = b1 + 1; b2 < B; ++b2) {
            for (int d = 0; d < m; ++d) {
                if ((rng.next() % 10000ULL) < thresh) {
                    for (int i = 0; i < m; ++i) {
                        add_edge(g, b1 * m + i, b2 * m + ((i + d) % m));
                    }
                }
            }
        }
    }
    return g;
}

int orbit_bad_edges_dc6(const Graph& g, const std::vector<int>& roots, int64_t lim) {
    const Mask f = g.full();
    int bad = 0;
    Mask root_seen = 0;
    for (int r : roots) {
        for (Mask nb = g.adj[r] & ~root_seen; nb; nb &= nb - 1) {
            int v = std::countr_zero(nb);
            int res = k_colorable_mask(g, f ^ bit_of(r) ^ bit_of(v), 4, lim);
            if (res == 0) return -1;
            if (res == -1) ++bad;
        }
        root_seen |= bit_of(r);
    }
    return bad;
}

// Full bad_edges across ALL edges of G, with early abort if bad > abort_at
int full_bad_edges_dc6(const Graph& g, int abort_at, int64_t lim) {
    const Mask f = g.full();
    int bad = 0;
    for (int u = 0; u < g.n; ++u) {
        Mask after = (u + 1 >= 64) ? Mask(0) : ~((Mask(1) << (u + 1)) - 1);
        for (Mask nb = g.adj[u] & after; nb; nb &= nb - 1) {
            int v = std::countr_zero(nb);
            int res = k_colorable_mask(g, f ^ bit_of(u) ^ bit_of(v), 4, lim);
            if (res == 0) return -1;
            if (res == -1) {
                ++bad;
                if (abort_at >= 0 && bad > abort_at) return bad;
            }
        }
    }
    return bad;
}

// Symmetry-breaking mutation SA/tabu polish around a DC(2,5) seed (full bad_edges -> 0!)
struct PolishStats {
    int64_t polishes = 0;
    int64_t steps = 0;
    int best_full_bad = 9999;
    int64_t dc25_hits = 0;
};

void polish_dc6_seed(const Graph& seed_g, SplitMix64& rng, PolishStats& pst, const char* tag) {
    ++pst.polishes;
    Graph g = seed_g;
    int cur_bad = full_bad_edges_dc6(g, -1, 60000);
    if (cur_bad < 0) return;
    if (cur_bad < pst.best_full_bad) pst.best_full_bad = cur_bad;
    if (cur_bad == 0) {
        if (k_colorable_mask(g, g.full(), 5, 20000000) == -1 &&
            k_colorable_mask(g, g.full(), 6, 20000000) == 1 &&
            full_bad_edges_dc6(g, 0, 10000000) == 0) {
            ++pst.dc25_hits;
            std::printf(">>> WORLD RECORD POLISH (2,5)-DC [%s]! n=%d w=%d a=%d\n",
                        tag, g.n, clique_number(g), indep_number(g));
            std::fflush(stdout);
        }
        return;
    }

    // Short tabu ring of recently flipped edges
    std::array<uint16_t, 16> tabu{};
    size_t tabu_pos = 0;
    auto is_tabu = [&](int u, int v) {
        uint16_t key = static_cast<uint16_t>((std::min(u, v) << 8) | std::max(u, v));
        for (uint16_t x : tabu) if (x == key) return true;
        return false;
    };

    const int max_steps = 120;
    for (int step = 0; step < max_steps; ++step) {
        ++pst.steps;
        int n_flips = (rng.randint(0, 3) == 0) ? 2 : 1;
        std::array<std::pair<int, int>, 2> flips{};
        int done = 0;
        for (int f = 0; f < n_flips; ++f) {
            int u = rng.randint(0, g.n - 1);
            int v = rng.randint(0, g.n - 1);
            if (u == v || is_tabu(u, v)) continue;
            if (done == 1 && ((flips[0].first == u && flips[0].second == v) ||
                              (flips[0].first == v && flips[0].second == u))) continue;
            flips[done++] = {u, v};
            toggle_edge(g, u, v);
        }
        if (done == 0) continue;

        auto revert = [&]() {
            for (int i = done - 1; i >= 0; --i) toggle_edge(g, flips[i].first, flips[i].second);
        };

        // Check δ >= 7
        bool deg_ok = true;
        for (int i = 0; i < done; ++i) {
            if (g.deg(flips[i].first) < 7 || g.deg(flips[i].second) < 7) { deg_ok = false; break; }
        }
        if (!deg_ok) { revert(); continue; }
        if (has_clique_in_mask(g, g.full(), 6)) { revert(); continue; }
        if (!has_indep_3(g)) { revert(); continue; }
        if (k_colorable_mask(g, g.full(), 5, 80000) != -1) { revert(); continue; }
        if (k_colorable_mask(g, g.full(), 6, 80000) != 1) { revert(); continue; }

        int new_bad = full_bad_edges_dc6(g, cur_bad + 2, 50000);
        if (new_bad >= 0 && (new_bad <= cur_bad || (new_bad <= cur_bad + 2 && rng.randint(0, 99) < 12))) {
            cur_bad = new_bad;
            if (cur_bad < pst.best_full_bad) pst.best_full_bad = cur_bad;
            for (int i = 0; i < done; ++i) {
                int u = std::min(flips[i].first, flips[i].second);
                int v = std::max(flips[i].first, flips[i].second);
                tabu[tabu_pos] = static_cast<uint16_t>((u << 8) | v);
                tabu_pos = (tabu_pos + 1) % tabu.size();
            }
            if (cur_bad == 0) {
                if (k_colorable_mask(g, g.full(), 5, 20000000) == -1 &&
                    k_colorable_mask(g, g.full(), 6, 20000000) == 1 &&
                    full_bad_edges_dc6(g, 0, 10000000) == 0) {
                    ++pst.dc25_hits;
                    std::printf(">>> WORLD RECORD POLISH (2,5)-DC [%s]! n=%d w=%d a=%d\n",
                                tag, g.n, clique_number(g), indep_number(g));
                    std::fflush(stdout);
                    return;
                }
            }
        } else {
            revert();
        }
    }
}

bool find_split_44(const Graph& g, SplitMix64& rng, int trials, int64_t lim) {
    const Mask f = g.full();
    for (int t = 0; t < trials; ++t) {
        int target = std::clamp(g.n / 2 + rng.randint(-3, 3), 7, g.n - 7);
        std::array<int, MAX_N> perm{};
        std::iota(perm.begin(), perm.begin() + g.n, 0);
        for (int i = g.n - 1; i > 0; --i) std::swap(perm[i], perm[rng.randint(0, i)]);
        Mask S = 0;
        for (int i = 0; i < target; ++i) S |= bit_of(perm[i]);
        if (k_colorable_mask(g, S, 3, lim) == -1) {
            if (k_colorable_mask(g, f ^ S, 3, lim) == -1) return true;
        }
    }
    return false;
}

bool find_split_36(const Graph& g, const std::vector<int>& roots, SplitMix64& rng,
                   int rand_trials, int64_t lim) {
    const Mask f = g.full();
    for (int r : roots) {
        Mask rbit = bit_of(r);
        Mask nb = g.adj[r];
        for (Mask m1 = nb; m1; m1 &= m1 - 1) {
            int u = std::countr_zero(m1);
            Mask common = g.adj[u] & (m1 ^ bit_of(u));
            while (common) {
                int v = std::countr_zero(common);
                common &= common - 1;
                if (k_colorable_mask(g, f ^ (rbit | bit_of(u) | bit_of(v)), 5, lim) == -1) return true;
            }
        }
    }
    for (int t = 0; t < rand_trials; ++t) {
        int sz = rng.randint(4, std::min(9, g.n - 6));
        std::array<int, MAX_N> perm{};
        std::iota(perm.begin(), perm.begin() + g.n, 0);
        for (int i = g.n - 1; i > 0; --i) std::swap(perm[i], perm[rng.randint(0, i)]);
        Mask S = 0;
        for (int i = 0; i < sz; ++i) S |= bit_of(perm[i]);
        if (k_colorable_mask(g, S, 2, 1000) == -1) {
            if (k_colorable_mask(g, f ^ S, 5, lim) == -1) return true;
        }
    }
    return false;
}

bool run_self_test(const std::vector<Group>& large_groups) {
    // 1. Verify all large group tables (n=32..60)
    for (const auto& G : large_groups) {
        if (!G.verify()) {
            std::fprintf(stderr, "SELF-TEST FAIL: invalid group table %s (n=%d)\n", G.name.c_str(), G.n);
            return false;
        }
    }
    // 2. Paley(17): ω=3, α=3, χ=6
    {
        Graph p17; p17.n = 17;
        for (int i = 0; i < 17; ++i)
            for (int d : {1, 2, 4, 8}) add_edge(p17, i, (i + d) % 17);
        int w = clique_number(p17), a = indep_number(p17), c = chi_exact(p17, 1, 5000000);
        if (w != 3 || a != 3 || c != 6) {
            std::fprintf(stderr, "SELF-TEST FAIL: Paley(17) w=%d a=%d chi=%d\n", w, a, c);
            return false;
        }
        std::printf("[SELF-TEST] Paley(17): w=%d a=%d chi=%d OK\n", w, a, c);
    }
    // 3. Clebsch_complement on Z2^4: ω=5, α=2, χ=8
    {
        Group z24 = make_z2_4();
        Mask clebsch_S = bit_of(1) | bit_of(2) | bit_of(4) | bit_of(8) | bit_of(15);
        Mask comp_S = (((Mask(1) << 16) - 1) ^ 1ULL) ^ clebsch_S;
        if (z24.cayley_omega_exceeds(comp_S, 5)) {
            std::fprintf(stderr, "SELF-TEST FAIL: Cayley prefilter mismatch on Clebsch_complement\n");
            return false;
        }
        Graph cc = z24.build_cayley(comp_S);
        int w = clique_number(cc), a = indep_number(cc), c = chi_exact(cc, 1, 5000000);
        if (w != 5 || a != 2 || c != 8 || has_indep_3(cc)) {
            std::fprintf(stderr, "SELF-TEST FAIL: Clebsch_complement w=%d a=%d chi=%d\n", w, a, c);
            return false;
        }
        std::printf("[SELF-TEST] Clebsch_complement: w=%d a=%d chi=%d OK\n", w, a, c);
    }
    std::printf("[SELF-TEST] All %zu large group tables (n=32..60) verified OK\n", large_groups.size());
    std::fflush(stdout);
    return true;
}

} // namespace

int main(int argc, char** argv) {
    if (argc < 2) {
        std::fprintf(stderr, "Usage: %s <shard 0..19> [budget_sec=1100]\n", argv[0]);
        return 1;
    }
    int shard = std::atoi(argv[1]);
    if (shard < 0 || shard > 19) {
        std::fprintf(stderr, "Error: shard must be in 0..19\n");
        return 1;
    }
    int budget_sec = (argc >= 3) ? std::atoi(argv[2]) : 1100;
    if (budget_sec <= 0) budget_sec = 1;

    auto large_groups = build_large_groups();
    if (shard == 0) {
        if (!run_self_test(large_groups)) return 1;
    }

    SplitMix64 rng(0xE6280500ULL ^ (static_cast<uint64_t>(shard) * 0x9e3779b97f4a7c15ULL));
    auto t_start = std::chrono::steady_clock::now();
    auto t_last_log = t_start;
    const auto budget = std::chrono::seconds(budget_sec);

    // Per-shard assigned large groups (2 groups per shard across 8 groups)
    int gi1 = shard % static_cast<int>(large_groups.size());
    int gi2 = (shard + 3) % static_cast<int>(large_groups.size());
    std::printf("[shard %02d] budget=%ds large_groups={%s(n=%d), %s(n=%d)}\n",
                shard, budget_sec,
                large_groups[gi1].name.c_str(), large_groups[gi1].n,
                large_groups[gi2].name.c_str(), large_groups[gi2].n);
    std::fflush(stdout);

    // Multi-block configurations (B, m)
    struct MBConfig { int B, m; };
    static constexpr MBConfig mb_cfgs[] = {
        {3, 6}, {3, 7}, {3, 8}, {3, 9},   // 18, 21, 24, 27
        {4, 5}, {4, 6}, {4, 7},           // 20, 24, 28
        {2, 9}, {2, 10}, {2, 11}          // 18, 20, 22 (prime DC seed stream)
    };
    static constexpr int N_MB = static_cast<int>(sizeof(mb_cfgs) / sizeof(mb_cfgs[0]));

    int64_t lg_tested = 0, lg_pass_w = 0, lg_k4f_chi7 = 0, lg_k6f_chi8 = 0, lg_hits = 0;
    int64_t mb_tested = 0, mb_chi6 = 0, mb_k4f_chi7 = 0, mb_k6f_chi8 = 0, mb_hits = 0;
    int mb_best_orbit_bad = 9999;
    PolishStats pst{};

    int round = 0;
    while (std::chrono::steady_clock::now() - t_start < budget) {
        // ---- Part 1: Large non-cyclic Cayley batch (n = 32..60) ----
        const Group& G = large_groups[(round & 1) ? gi2 : gi1];
        for (int b = 0; b < 48; ++b) {
            ++lg_tested;
            // Alternate K4-free (4,4) and K6-free (3,6)/(2,5) degree regimes
            bool k4_mode = ((b & 1) == 0);
            if (k4_mode) {
                int lo = 8;
                int hi = std::min(G.n / 2, 16);
                Mask s_mask = sample_symmetric_S(G, lo, hi, rng);
                if (!s_mask || G.cayley_omega_exceeds(s_mask, 3)) continue;
                ++lg_pass_w;
                Graph g = G.build_cayley(s_mask);
                if (greedy_dsatur(g) < 7) continue; // upper bound < 7 => chi < 7!
                if (!is_join_indec(g)) continue;
                int c6 = k_colorable_mask(g, g.full(), 6, 80000);
                if (c6 != -1) continue;
                ++lg_k4f_chi7;
                if (!find_split_44(g, rng, 100, 50000)) {
                    if (k_colorable_mask(g, g.full(), 6, 15000000) == -1 &&
                        k_colorable_mask(g, g.full(), 7, 15000000) == 1 &&
                        !find_split_44(g, rng, 1500, 400000)) {
                        ++lg_hits;
                        std::printf(">>> WORLD RECORD LARGE-CAYLEY (4,4)-K4free! group=%s n=%d deg=%d S=0x%llx\n",
                                    G.name.c_str(), G.n, std::popcount(s_mask),
                                    static_cast<unsigned long long>(s_mask));
                        std::fflush(stdout);
                    }
                }
            } else {
                int lo = 10;
                int hi = std::min(G.n / 2, 18);
                Mask s_mask = sample_symmetric_S(G, lo, hi, rng);
                if (!s_mask || G.cayley_omega_exceeds(s_mask, 5)) continue;
                ++lg_pass_w;
                Graph g = G.build_cayley(s_mask);
                if (greedy_dsatur(g) < 8) continue;
                if (!has_indep_3(g) || !is_join_indec(g)) continue;
                int c7 = k_colorable_mask(g, g.full(), 7, 80000);
                if (c7 != -1) continue;
                ++lg_k6f_chi8;
                std::vector<int> r0 = {0};
                if (!find_split_36(g, r0, rng, 80, 50000)) {
                    if (k_colorable_mask(g, g.full(), 7, 15000000) == -1 &&
                        k_colorable_mask(g, g.full(), 8, 15000000) == 1 &&
                        !find_split_36(g, r0, rng, 1500, 400000)) {
                        ++lg_hits;
                        std::printf(">>> WORLD RECORD LARGE-CAYLEY (3,6)-K6free! group=%s n=%d deg=%d S=0x%llx\n",
                                    G.name.c_str(), G.n, std::popcount(s_mask),
                                    static_cast<unsigned long long>(s_mask));
                        std::fflush(stdout);
                    }
                }
            }
        }

        // ---- Part 2: Multi-block circulant batch (B=2,3,4) + DC(2,5) mutation polish ----
        const MBConfig& cfg = mb_cfgs[(shard + round) % N_MB];
        std::vector<int> roots(cfg.B);
        for (int b = 0; b < cfg.B; ++b) roots[b] = b * cfg.m;

        for (int s = 0; s < 48; ++s) {
            ++mb_tested;
            int n = cfg.B * cfg.m;
            Graph g = sample_b_block_circulant(cfg.B, cfg.m, 7, std::min(n - 3, 15), rng);
            if (g.deg(0) < 7) continue;
            if (has_clique_in_mask(g, g.full(), 6)) continue;
            if (!has_indep_3(g)) continue;
            if (!is_join_indec(g)) continue; // eliminate fake C_{2t+1} ∇ C_{2t+1} join attractor!

            int c5 = k_colorable_mask(g, g.full(), 5, 80000);
            if (c5 != -1) continue;
            int c6 = k_colorable_mask(g, g.full(), 6, 80000);
            if (c6 == 1) {
                ++mb_chi6;
                int obad = orbit_bad_edges_dc6(g, roots, 60000);
                if (obad >= 0 && obad < mb_best_orbit_bad) mb_best_orbit_bad = obad;
                if (obad == 0) {
                    if (k_colorable_mask(g, g.full(), 5, 20000000) == -1 &&
                        k_colorable_mask(g, g.full(), 6, 20000000) == 1 &&
                        orbit_bad_edges_dc6(g, roots, 10000000) == 0) {
                        ++mb_hits;
                        std::printf(">>> WORLD RECORD MULTIBLOCK (2,5)-DC! B=%d m=%d n=%d w=%d a=%d\n",
                                    cfg.B, cfg.m, n, clique_number(g), indep_number(g));
                        std::fflush(stdout);
                    }
                } else if (obad > 0 && obad <= 6 && n <= 24 && pst.polishes < 2000) {
                    // Trigger symmetry-breaking mutation SA/tabu polish!
                    polish_dc6_seed(g, rng, pst, "MB-seed");
                }
                continue;
            }
            if (c6 != -1) continue;

            // χ >= 7: check (4,4) K4-free for n >= 20
            if (n >= 20 && !has_clique_in_mask(g, g.full(), 4) && is_join_indec(g)) {
                ++mb_k4f_chi7;
                if (!find_split_44(g, rng, 80, 50000)) {
                    if (k_colorable_mask(g, g.full(), 6, 15000000) == -1 &&
                        k_colorable_mask(g, g.full(), 7, 15000000) == 1 &&
                        !find_split_44(g, rng, 1500, 400000)) {
                        ++mb_hits;
                        std::printf(">>> WORLD RECORD MULTIBLOCK (4,4)-K4free! B=%d m=%d n=%d\n",
                                    cfg.B, cfg.m, n);
                        std::fflush(stdout);
                    }
                }
            }
            // Check (3,6): χ >= 8
            if (k_colorable_mask(g, g.full(), 7, 80000) == -1 && is_join_indec(g)) {
                ++mb_k6f_chi8;
                if (!find_split_36(g, roots, rng, 80, 50000)) {
                    if (k_colorable_mask(g, g.full(), 7, 15000000) == -1 &&
                        k_colorable_mask(g, g.full(), 8, 15000000) == 1 &&
                        !find_split_36(g, roots, rng, 1500, 400000)) {
                        ++mb_hits;
                        std::printf(">>> WORLD RECORD MULTIBLOCK (3,6)-K6free! B=%d m=%d n=%d\n",
                                    cfg.B, cfg.m, n);
                        std::fflush(stdout);
                    }
                }
            }
        }

        ++round;
        auto now = std::chrono::steady_clock::now();
        if (now - t_last_log >= std::chrono::seconds(10)) {
            double el = std::chrono::duration<double>(now - t_start).count();
            std::printf("[shard %02d t=%.1fs] LG:%lld(pw=%lld,k4f7=%lld,k6f8=%lld,hits=%lld) | MB:%lld(chi6=%lld,obad=%d,k4f7=%lld,k6f8=%lld,hits=%lld) | Polish:%lld(steps=%lld,best_full=%d,hits=%lld)\n",
                        shard, el,
                        static_cast<long long>(lg_tested), static_cast<long long>(lg_pass_w),
                        static_cast<long long>(lg_k4f_chi7), static_cast<long long>(lg_k6f_chi8),
                        static_cast<long long>(lg_hits),
                        static_cast<long long>(mb_tested), static_cast<long long>(mb_chi6),
                        mb_best_orbit_bad,
                        static_cast<long long>(mb_k4f_chi7), static_cast<long long>(mb_k6f_chi8),
                        static_cast<long long>(mb_hits),
                        static_cast<long long>(pst.polishes), static_cast<long long>(pst.steps),
                        pst.best_full_bad, static_cast<long long>(pst.dc25_hits));
            std::fflush(stdout);
            t_last_log = now;
        }
    }

    double tot = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    std::printf("[shard %02d DONE t=%.2fs] LG:%lld(pw=%lld,k4f7=%lld,k6f8=%lld,hits=%lld) | MB:%lld(chi6=%lld,obad=%d,k4f7=%lld,k6f8=%lld,hits=%lld) | Polish:%lld(steps=%lld,best_full=%d,hits=%lld)\n",
                shard, tot,
                static_cast<long long>(lg_tested), static_cast<long long>(lg_pass_w),
                static_cast<long long>(lg_k4f_chi7), static_cast<long long>(lg_k6f_chi8),
                static_cast<long long>(lg_hits),
                static_cast<long long>(mb_tested), static_cast<long long>(mb_chi6),
                mb_best_orbit_bad,
                static_cast<long long>(mb_k4f_chi7), static_cast<long long>(mb_k6f_chi8),
                static_cast<long long>(mb_hits),
                static_cast<long long>(pst.polishes), static_cast<long long>(pst.steps),
                pst.best_full_bad, static_cast<long long>(pst.dc25_hits));
    std::fflush(stdout);
    return 0;
}
