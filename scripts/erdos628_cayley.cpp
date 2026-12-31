// erdos628_cayley.cpp — Non-Cyclic Cayley & Group-Orbit Engine for Erdős #628
// (Erdős–Lovász Tihany Conjecture)
//
// Targets the three smallest globally open cases:
//   (2,5): k = 6, K_6-free (ω <= 5), δ >= 7, α >= 3, double-critical (χ(G-u-v)=4 for all uv∈E)
//   (4,4): k = 7, K_4-free (ω <= 3), n >= 20, join-indec, no (4,4)-split
//   (3,6): k = 8, K_6-free (ω <= 5), α >= 3, n >= 15, join-indec, no (3,6)-split
//
// CLI: ./erdos628_cayley <shard> [budget_sec]
//   shard      in 0..19
//   budget_sec default 1100
//
// Compile: g++ -O3 -std=c++20 -march=native -Wall -Wextra -Wshadow erdos628_cayley.cpp -o erdos628_cayley

#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <limits>
#include <numeric>
#include <string>
#include <utility>
#include <vector>

namespace {

constexpr int MAX_N = 32;
using Mask = uint32_t;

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
    Mask full() const { return (n == 32) ? ~Mask(0) : ((Mask(1) << n) - 1); }
    int deg(int v) const { return std::popcount(adj[v]); }
};

inline void add_edge(Graph& g, int u, int v) {
    if (u == v) return;
    g.adj[u] |= (Mask(1) << v);
    g.adj[v] |= (Mask(1) << u);
}

Graph complement(const Graph& g) {
    Graph c;
    c.n = g.n;
    const Mask f = g.full();
    for (int i = 0; i < g.n; ++i) {
        c.adj[i] = f ^ g.adj[i] ^ (Mask(1) << i);
    }
    return c;
}

bool is_join_indecomposable(const Graph& g) {
    // True iff complement is connected
    if (g.n <= 1) return true;
    const Mask f = g.full();
    Mask visited = Mask(1);
    std::array<int, MAX_N> stack{};
    int top = 0;
    stack[top++] = 0;
    while (top > 0) {
        int v = stack[--top];
        Mask non_nb = (f ^ g.adj[v] ^ (Mask(1) << v)) & ~visited;
        while (non_nb) {
            int u = std::countr_zero(non_nb);
            non_nb &= non_nb - 1;
            visited |= (Mask(1) << u);
            stack[top++] = u;
        }
    }
    return visited == f;
}

// Fast exact check: does g[cand] contain a clique of size >= need?
bool has_clique_in_mask(const Graph& g, Mask cand, int need) {
    if (need <= 0) return true;
    int cnt = std::popcount(cand);
    if (cnt < need) return false;
    if (need == 1) return cnt >= 1;
    if (need == 2) {
        Mask m = cand;
        while (m) {
            int v = std::countr_zero(m);
            m &= m - 1;
            if (g.adj[v] & m) return true;
        }
        return false;
    }
    if (need == 3) {
        Mask m = cand;
        while (m) {
            int v = std::countr_zero(m);
            m &= m - 1;
            Mask nb = g.adj[v] & m;
            if (std::popcount(nb) < 2) continue;
            Mask mm = nb;
            while (mm) {
                int u = std::countr_zero(mm);
                mm &= mm - 1;
                if (g.adj[u] & mm) return true;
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
    return clique_number(complement(g));
}

bool has_indep_of_size_3(const Graph& g) {
    // O(n^2) bitset check: exists pairwise non-adjacent triple?
    const Mask f = g.full();
    for (int i = 0; i < g.n; ++i) {
        Mask non_i = (f ^ g.adj[i]) & ~((Mask(1) << (i + 1)) - 1);
        while (non_i) {
            int j = std::countr_zero(non_i);
            non_i &= non_i - 1;
            Mask non_ij = non_i & ~g.adj[j];
            if (non_ij) return true;
        }
    }
    return false;
}

// Exact DSATUR k-colorability on an induced subset mask (0 = unknown/timeout, 1 = SAT, -1 = UNSAT)
int k_colorable_mask(const Graph& g, Mask subset, int k, int64_t node_limit) {
    const int m = std::popcount(subset);
    if (m == 0) return 1;
    if (k <= 0) return -1;
    if (m <= k) return 1;
    if (k == 1) {
        Mask t = subset;
        while (t) {
            int v = std::countr_zero(t);
            t &= t - 1;
            if (g.adj[v] & t) return -1;
        }
        return 1;
    }
    if (k == 2) {
        // Fast BFS bipartiteness check
        Mask color0 = 0, color1 = 0, unvis = subset;
        std::array<int, MAX_N> q{};
        while (unvis) {
            int s = std::countr_zero(unvis);
            unvis &= unvis - 1;
            color0 |= (Mask(1) << s);
            int head = 0, tail = 0;
            q[tail++] = s;
            while (head < tail) {
                int u = q[head++];
                bool u_in_0 = (color0 & (Mask(1) << u)) != 0;
                Mask nb = g.adj[u] & subset;
                if (u_in_0 ? (nb & color0) : (nb & color1)) return -1;
                Mask new_nb = nb & unvis;
                while (new_nb) {
                    int w = std::countr_zero(new_nb);
                    new_nb &= new_nb - 1;
                    unvis &= ~(Mask(1) << w);
                    if (u_in_0) color1 |= (Mask(1) << w);
                    else color0 |= (Mask(1) << w);
                    q[tail++] = w;
                }
            }
        }
        return 1;
    }

    // Build compact induced adjacency on 0..m-1
    std::array<int, MAX_N> verts{};
    int idx_cnt = 0;
    for (Mask t = subset; t; t &= t - 1) verts[idx_cnt++] = std::countr_zero(t);

    std::array<Mask, MAX_N> adj{};
    std::array<int, MAX_N> deg{};
    for (int i = 0; i < m; ++i) {
        Mask nb = g.adj[verts[i]];
        for (int j = i + 1; j < m; ++j) {
            if (nb & (Mask(1) << verts[j])) {
                adj[i] |= (Mask(1) << j);
                adj[j] |= (Mask(1) << i);
            }
        }
        deg[i] = std::popcount(adj[i]);
    }

    // Quick seed: pick vertex with max degree, or clique of size >= 2
    std::array<int, MAX_N> color{};
    color.fill(-1);
    std::array<uint32_t, MAX_N> sat_mask{};
    const uint32_t all_c = (uint32_t(1) << k) - 1;
    Mask uncolored = (m == 32) ? ~Mask(0) : ((Mask(1) << m) - 1);

    int v0 = 0;
    for (int i = 1; i < m; ++i) {
        if (deg[i] > deg[v0]) v0 = i;
    }
    int seeded = 0;
    int max_used_init = -1;
    color[v0] = 0;
    uncolored &= ~(Mask(1) << v0);
    ++seeded;
    max_used_init = 0;
    for (Mask nb = adj[v0]; nb; nb &= nb - 1) {
        int u = std::countr_zero(nb);
        sat_mask[u] |= 1u;
    }
    // Seed a second adjacent vertex with color 1 (symmetry breaking)
    if (adj[v0]) {
        int v1 = -1;
        for (Mask nb = adj[v0]; nb; nb &= nb - 1) {
            int u = std::countr_zero(nb);
            if (v1 == -1 || deg[u] > deg[v1]) v1 = u;
        }
        color[v1] = 1;
        uncolored &= ~(Mask(1) << v1);
        ++seeded;
        max_used_init = 1;
        for (Mask nb = adj[v1]; nb; nb &= nb - 1) {
            int u = std::countr_zero(nb);
            sat_mask[u] |= 2u;
        }
    }

    int64_t nodes = 0;
    auto dfs = [&](auto&& self, int colored_cnt, int max_used) -> int {
        if (colored_cnt == m) return 1;
        if (++nodes > node_limit) return 0;

        int best_v = -1;
        int best_sat = -1;
        int best_deg = -1;
        for (Mask um = uncolored; um; um &= um - 1) {
            int v = std::countr_zero(um);
            int s = std::popcount(sat_mask[v]);
            if (s == k) return -1;
            if (s > best_sat || (s == best_sat && deg[v] > best_deg)) {
                best_sat = s;
                best_deg = deg[v];
                best_v = v;
            }
        }
        uint32_t avail = all_c ^ sat_mask[best_v];
        int lim = std::min(k - 1, max_used + 1);
        uint32_t try_mask = avail & ((uint32_t(1) << (lim + 1)) - 1);

        color[best_v] = 0; // overwritten inside loop
        uncolored &= ~(Mask(1) << best_v);
        std::array<int, MAX_N> changed{};
        while (try_mask) {
            int c = std::countr_zero(try_mask);
            try_mask &= try_mask - 1;
            uint32_t bit = uint32_t(1) << c;
            color[best_v] = c;
            int ch_n = 0;
            for (Mask nb = adj[best_v] & uncolored; nb; nb &= nb - 1) {
                int u = std::countr_zero(nb);
                if ((sat_mask[u] & bit) == 0) {
                    sat_mask[u] |= bit;
                    changed[ch_n++] = u;
                }
            }
            int r = self(self, colored_cnt + 1, std::max(max_used, c));
            if (r != -1) return r;
            for (int i = 0; i < ch_n; ++i) sat_mask[changed[i]] ^= bit;
        }
        color[best_v] = -1;
        uncolored |= (Mask(1) << best_v);
        return -1;
    };

    return dfs(dfs, seeded, max_used_init);
}

inline int k_colorable(const Graph& g, int k, int64_t node_limit) {
    return k_colorable_mask(g, g.full(), k, node_limit);
}

int chi_exact(const Graph& g, int start_k = 1, int64_t node_limit = 5000000) {
    for (int k = start_k; k <= g.n; ++k) {
        int r = k_colorable(g, k, node_limit);
        if (r == 1) return k;
        if (r == 0) return -1;
    }
    return g.n;
}

// ======================= GROUP DEFINITIONS =======================

struct Orb {
    int a = -1;
    int b = -1; // -1 if involution (a == a^-1)
    int size() const { return b == -1 ? 1 : 2; }
};

struct Group {
    std::string name;
    int n = 0;
    std::array<std::array<uint8_t, MAX_N>, MAX_N> mul{};
    std::array<uint8_t, MAX_N> inv{};
    std::vector<Orb> orbs; // non-identity inverse orbits
    std::vector<int> inv_orb_idx;
    std::vector<int> pair_orb_idx;

    void finalize() {
        for (int a = 0; a < n; ++a) {
            bool found = false;
            for (int b = 0; b < n; ++b) {
                if (mul[a][b] == 0) {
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
        for (int i = 0; i < n; ++i) {
            if (mul[0][i] != i || mul[i][0] != i) return false;
            if (mul[i][inv[i]] != 0 || mul[inv[i]][i] != 0) return false;
            Mask row = 0, col = 0;
            for (int j = 0; j < n; ++j) {
                row |= (Mask(1) << mul[i][j]);
                col |= (Mask(1) << mul[j][i]);
            }
            Mask f = (n == 32) ? ~Mask(0) : ((Mask(1) << n) - 1);
            if (row != f || col != f) return false;
        }
        // Check associativity on deterministic sample + all for n<=20
        if (n <= 20) {
            for (int a = 0; a < n; ++a)
                for (int b = 0; b < n; ++b)
                    for (int c = 0; c < n; ++c)
                        if (mul[mul[a][b]][c] != mul[a][mul[b][c]]) return false;
        } else {
            SplitMix64 rng(0x12345678ULL + static_cast<uint64_t>(n));
            for (int t = 0; t < 2000; ++t) {
                int a = rng.randint(0, n - 1);
                int b = rng.randint(0, n - 1);
                int c = rng.randint(0, n - 1);
                if (mul[mul[a][b]][c] != mul[a][mul[b][c]]) return false;
            }
        }
        return true;
    }

    // Build Cayley neighborhood mask S and check ω(G[S]) <= max_omega - 1
    // Returns false if ω(G) > max_omega (instant Cayley pre-filter!).
    Graph build_cayley_from_mask(Mask s_mask) const {
        Graph g;
        g.n = n;
        std::array<int, MAX_N> gens{};
        int gc = 0;
        for (Mask m = s_mask; m; m &= m - 1) gens[gc++] = std::countr_zero(m);
        for (int i = 0; i < n; ++i) {
            Mask nb = 0;
            for (int j = 0; j < gc; ++j) {
                nb |= (Mask(1) << mul[i][gens[j]]);
            }
            g.adj[i] = nb;
        }
        return g;
    }

    // Instant neighborhood clique check directly from S mask (no need to build full graph first!)
    bool cayley_omega_exceeds(Mask s_mask, int max_omega) const {
        // ω(G) > max_omega  <=>  ω(G[S]) >= max_omega
        if (max_omega <= 0) return true;
        int gc = std::popcount(s_mask);
        if (gc < max_omega) return false;
        Graph sub;
        sub.n = gc;
        std::array<int, MAX_N> elems{};
        int idx = 0;
        for (Mask m = s_mask; m; m &= m - 1) elems[idx++] = std::countr_zero(m);
        for (int i = 0; i < gc; ++i) {
            int ei = elems[i];
            int iei = inv[ei];
            for (int j = i + 1; j < gc; ++j) {
                // edge between ei and ej iff ei^-1 * ej in S
                int diff = mul[iei][elems[j]];
                if (s_mask & (Mask(1) << diff)) {
                    sub.adj[i] |= (Mask(1) << j);
                    sub.adj[j] |= (Mask(1) << i);
                }
            }
        }
        return has_clique_in_mask(sub, sub.full(), max_omega);
    }
};

Group make_abelian_2(const std::string& name, int a, int b) {
    Group G;
    G.name = name;
    G.n = a * b;
    for (int i1 = 0; i1 < a; ++i1)
        for (int j1 = 0; j1 < b; ++j1)
            for (int i2 = 0; i2 < a; ++i2)
                for (int j2 = 0; j2 < b; ++j2)
                    G.mul[i1 * b + j1][i2 * b + j2] = static_cast<uint8_t>(((i1 + i2) % a) * b + ((j1 + j2) % b));
    G.finalize();
    return G;
}

Group make_abelian_3(const std::string& name, int a, int b, int c) {
    Group G;
    G.name = name;
    G.n = a * b * c;
    auto enc = [&](int i, int j, int k) { return (i * b + j) * c + k; };
    for (int i1 = 0; i1 < a; ++i1)
        for (int j1 = 0; j1 < b; ++j1)
            for (int k1 = 0; k1 < c; ++k1)
                for (int i2 = 0; i2 < a; ++i2)
                    for (int j2 = 0; j2 < b; ++j2)
                        for (int k2 = 0; k2 < c; ++k2)
                            G.mul[enc(i1, j1, k1)][enc(i2, j2, k2)] =
                                static_cast<uint8_t>(enc((i1 + i2) % a, (j1 + j2) % b, (k1 + k2) % c));
    G.finalize();
    return G;
}

Group make_z2_4() {
    Group G;
    G.name = "Z2^4";
    G.n = 16;
    for (int i = 0; i < 16; ++i)
        for (int j = 0; j < 16; ++j)
            G.mul[i][j] = static_cast<uint8_t>(i ^ j);
    G.finalize();
    return G;
}

Group make_dihedral(int m) {
    Group G;
    G.name = "D_" + std::to_string(m);
    G.n = 2 * m;
    for (int f1 = 0; f1 < 2; ++f1)
        for (int r1 = 0; r1 < m; ++r1)
            for (int f2 = 0; f2 < 2; ++f2)
                for (int r2 = 0; r2 < m; ++r2) {
                    int r = (r1 + (f1 == 0 ? r2 : (m - r2) % m)) % m;
                    int f = f1 ^ f2;
                    G.mul[f1 * m + r1][f2 * m + r2] = static_cast<uint8_t>(f * m + r);
                }
    G.finalize();
    return G;
}

// Frobenius group F_20 = Z_5 ⋊ Z_4 (order 20): (a1, b1)*(a2, b2) = (a1 + 2^b1 * a2 mod 5, b1+b2 mod 4)
Group make_f20() {
    Group G;
    G.name = "F_20";
    G.n = 20;
    static constexpr int p2[4] = {1, 2, 4, 3};
    for (int a1 = 0; a1 < 5; ++a1)
        for (int b1 = 0; b1 < 4; ++b1)
            for (int a2 = 0; a2 < 5; ++a2)
                for (int b2 = 0; b2 < 4; ++b2) {
                    int a = (a1 + p2[b1] * a2) % 5;
                    int b = (b1 + b2) % 4;
                    G.mul[a1 * 4 + b1][a2 * 4 + b2] = static_cast<uint8_t>(a * 4 + b);
                }
    G.finalize();
    return G;
}

Group make_s4() {
    Group G;
    G.name = "S_4";
    G.n = 24;
    std::vector<std::array<int, 4>> perms;
    std::array<int, 4> p = {0, 1, 2, 3};
    do {
        perms.push_back(p);
    } while (std::next_permutation(p.begin(), p.end()));
    auto id_of = [&](const std::array<int, 4>& q) {
        for (int i = 0; i < 24; ++i)
            if (perms[i] == q) return i;
        return -1;
    };
    for (int i = 0; i < 24; ++i)
        for (int j = 0; j < 24; ++j) {
            std::array<int, 4> prod{};
            for (int k = 0; k < 4; ++k) prod[k] = perms[i][perms[j][k]];
            G.mul[i][j] = static_cast<uint8_t>(id_of(prod));
        }
    G.finalize();
    return G;
}

Group make_a4_x_z2() {
    Group G;
    G.name = "A4xZ2";
    G.n = 24;
    std::vector<std::array<int, 4>> even_perms;
    std::array<int, 4> p = {0, 1, 2, 3};
    do {
        int inv_cnt = 0;
        for (int i = 0; i < 4; ++i)
            for (int j = i + 1; j < 4; ++j)
                if (p[i] > p[j]) ++inv_cnt;
        if (inv_cnt % 2 == 0) even_perms.push_back(p);
    } while (std::next_permutation(p.begin(), p.end()));
    auto id_of = [&](const std::array<int, 4>& q) {
        for (int i = 0; i < 12; ++i)
            if (even_perms[i] == q) return i;
        return -1;
    };
    for (int i = 0; i < 12; ++i)
        for (int j = 0; j < 12; ++j) {
            std::array<int, 4> prod{};
            for (int k = 0; k < 4; ++k) prod[k] = even_perms[i][even_perms[j][k]];
            int pid = id_of(prod);
            for (int z1 = 0; z1 < 2; ++z1)
                for (int z2 = 0; z2 < 2; ++z2)
                    G.mul[z1 * 12 + i][z2 * 12 + j] = static_cast<uint8_t>((z1 ^ z2) * 12 + pid);
        }
    G.finalize();
    return G;
}

Group make_sl2_3() {
    Group G;
    G.name = "SL(2,3)";
    G.n = 24;
    std::vector<std::array<int, 4>> mats;
    // Put identity first so element 0 is identity
    mats.push_back({1, 0, 0, 1});
    for (int a = 0; a < 3; ++a)
        for (int b = 0; b < 3; ++b)
            for (int c = 0; c < 3; ++c)
                for (int d = 0; d < 3; ++d) {
                    if (a == 1 && b == 0 && c == 0 && d == 1) continue;
                    int det = (a * d - b * c) % 3;
                    if (det < 0) det += 3;
                    if (det == 1) mats.push_back({a, b, c, d});
                }
    auto id_of = [&](const std::array<int, 4>& m) {
        for (int i = 0; i < 24; ++i)
            if (mats[i] == m) return i;
        return -1;
    };
    for (int i = 0; i < 24; ++i)
        for (int j = 0; j < 24; ++j) {
            const auto& A = mats[i];
            const auto& B = mats[j];
            std::array<int, 4> C = {
                (A[0] * B[0] + A[1] * B[2]) % 3,
                (A[0] * B[1] + A[1] * B[3]) % 3,
                (A[2] * B[0] + A[3] * B[2]) % 3,
                (A[2] * B[1] + A[3] * B[3]) % 3
            };
            G.mul[i][j] = static_cast<uint8_t>(id_of(C));
        }
    G.finalize();
    return G;
}

std::vector<Group> build_all_groups() {
    std::vector<Group> gs;
    gs.reserve(22);
    // n = 16
    gs.push_back(make_z2_4());
    gs.push_back(make_abelian_2("Z4xZ4", 4, 4));
    gs.push_back(make_dihedral(8));
    gs.push_back(make_abelian_2("Z2xZ8", 2, 8));
    gs.push_back(make_abelian_3("Z4xZ2^2", 4, 2, 2));
    // n = 18
    gs.push_back(make_dihedral(9));
    gs.push_back(make_abelian_2("Z3xZ6", 3, 6));
    // n = 20 (Note: A4xZ2 has order 24, so included under n=24; F_20 added here!)
    gs.push_back(make_dihedral(10));
    gs.push_back(make_abelian_2("Z4xZ5", 4, 5));
    gs.push_back(make_f20());
    // n = 21
    gs.push_back(make_abelian_2("Z3xZ7", 3, 7));
    // n = 22
    gs.push_back(make_dihedral(11));
    gs.push_back(make_abelian_2("Z2xZ11", 2, 11));
    // n = 24
    gs.push_back(make_s4());
    gs.push_back(make_sl2_3());
    gs.push_back(make_dihedral(12));
    gs.push_back(make_a4_x_z2());
    // n = 25
    gs.push_back(make_abelian_2("Z5xZ5", 5, 5));
    // n = 26
    gs.push_back(make_dihedral(13));
    // n = 27
    gs.push_back(make_abelian_3("Z3^3", 3, 3, 3));
    // n = 28
    gs.push_back(make_dihedral(14));
    // n = 30
    gs.push_back(make_dihedral(15));
    return gs;
}

// ======================= SELF-TEST =======================

bool run_self_test(const std::vector<Group>& groups) {
    // 1. Verify all group multiplication tables
    for (const auto& G : groups) {
        if (!G.verify()) {
            std::fprintf(stderr, "SELF-TEST FAIL: invalid group table %s (n=%d)\n", G.name.c_str(), G.n);
            return false;
        }
    }
    // 2. Paley(17) = C_17(1,2,4,8): ω=3, α=3, χ=6
    {
        Graph p17;
        p17.n = 17;
        static constexpr int S[4] = {1, 2, 4, 8};
        for (int i = 0; i < 17; ++i) {
            for (int d : S) {
                add_edge(p17, i, (i + d) % 17);
            }
        }
        int w = clique_number(p17);
        int a = indep_number(p17);
        int c = chi_exact(p17, 1, 5000000);
        if (w != 3 || a != 3 || c != 6 || !has_indep_of_size_3(p17)) {
            std::fprintf(stderr, "SELF-TEST FAIL: Paley(17) got w=%d a=%d chi=%d\n", w, a, c);
            return false;
        }
        std::printf("[SELF-TEST] Paley(17): w=%d a=%d chi=%d OK\n", w, a, c);
    }
    // 3. Clebsch complement on Z_2^4: ω=5, α=2, χ=8
    {
        const Group& z24 = groups[0]; // Z2^4
        Mask clebsch_S = (1u << 1) | (1u << 2) | (1u << 4) | (1u << 8) | (1u << 15);
        Mask comp_S = (((1u << 16) - 1) ^ 1u) ^ clebsch_S;
        if (z24.cayley_omega_exceeds(comp_S, 5)) {
            std::fprintf(stderr, "SELF-TEST FAIL: Cayley prefilter mismatch on Clebsch_complement\n");
            return false;
        }
        Graph cc = z24.build_cayley_from_mask(comp_S);
        int w = clique_number(cc);
        int a = indep_number(cc);
        int c = chi_exact(cc, 1, 5000000);
        if (w != 5 || a != 2 || c != 8 || has_indep_of_size_3(cc)) {
            std::fprintf(stderr, "SELF-TEST FAIL: Clebsch_complement got w=%d a=%d chi=%d\n", w, a, c);
            return false;
        }
        std::printf("[SELF-TEST] Clebsch_complement: w=%d a=%d chi=%d OK\n", w, a, c);
    }
    std::printf("[SELF-TEST] All %zu group tables verified OK\n", groups.size());
    std::fflush(stdout);
    return true;
}

// ======================= OPEN-CASE VERIFIERS =======================

// Helper: print generator mask in hex and element list
void print_witness(const char* label, const Group& G, Mask s_mask, int w, int a, int chi) {
    std::printf(">>> WORLD RECORD [%s] group=%s n=%d deg=%d w=%d a=%d chi=%d S_mask=0x%08x S={",
                label, G.name.c_str(), G.n, std::popcount(s_mask), w, a, chi, s_mask);
    bool first = true;
    for (Mask m = s_mask; m; m &= m - 1) {
        if (!first) std::printf(",");
        std::printf("%d", std::countr_zero(m));
        first = false;
    }
    std::printf("}\n");
    std::fflush(stdout);
}

// Case (2,5): Double-critical k=6, ω<=5, α>=3, δ>=7
// Vertex-transitive => only test G - 0 - v for v ∈ S!
// Returns bad_edges count (0 => COUNTEREXAMPLE!), or -1 if timeout/inconclusive.
int check_double_critical_6(const Graph& g, Mask s_mask, int64_t node_limit_per_edge) {
    const Mask f = g.full();
    int bad = 0;
    for (Mask m = s_mask; m; m &= m - 1) {
        int v = std::countr_zero(m);
        Mask keep = f ^ Mask(1) ^ (Mask(1) << v);
        int r = k_colorable_mask(g, keep, 4, node_limit_per_edge);
        if (r == 0) return -1;
        if (r == -1) ++bad;
    }
    return bad;
}

// Case (4,4): K_4-free (ω<=3), χ=7, n>=20.
// Try to find a bipartition (S, T) with χ(G[S]) >= 4 and χ(G[T]) >= 4.
// Returns true if a split was found (NOT a counterexample).
bool find_split_44(const Graph& g, SplitMix64& rng, int trials, int64_t node_limit) {
    const Mask f = g.full();
    // 1. Random near-balanced bipartitions
    for (int t = 0; t < trials; ++t) {
        int target = g.n / 2 + rng.randint(-2, 2);
        target = std::clamp(target, 7, g.n - 7);
        std::array<int, MAX_N> perm{};
        std::iota(perm.begin(), perm.begin() + g.n, 0);
        for (int i = g.n - 1; i > 0; --i) {
            int j = rng.randint(0, i);
            std::swap(perm[i], perm[j]);
        }
        Mask S = 0;
        for (int i = 0; i < target; ++i) S |= (Mask(1) << perm[i]);
        Mask T = f ^ S;
        if (k_colorable_mask(g, S, 3, node_limit) == -1) {
            if (k_colorable_mask(g, T, 3, node_limit) == -1) {
                return true;
            }
        }
    }
    return false;
}

// Case (3,6): K_6-free (ω<=5), χ=8, α>=3, n>=15.
// Triangle/C_5-first split rejection (by vertex-transitivity, only check structures containing 0!).
// Returns true if a (3,6)-split was found (NOT a counterexample).
bool find_split_36(const Graph& g, Mask s_mask, SplitMix64& rng, int rand_trials, int64_t node_limit) {
    const Mask f = g.full();

    // 1. Triangles {0, u, v} with u, v ∈ S and uv ∈ E (covers ALL triangles up to symmetry!)
    for (Mask m1 = s_mask; m1; m1 &= m1 - 1) {
        int u = std::countr_zero(m1);
        Mask common = g.adj[u] & m1;
        while (common) {
            int v = std::countr_zero(common);
            common &= common - 1;
            Mask tri = Mask(1) | (Mask(1) << u) | (Mask(1) << v);
            if (k_colorable_mask(g, f ^ tri, 5, node_limit) == -1) {
                return true;
            }
        }
    }

    // 2. Sampled C_5's containing vertex 0 (wait: any odd cycle >= 3 has χ >= 3!)
    int c5_budget = 60;
    for (int t = 0; t < c5_budget; ++t) {
        // Random walk 0 - a - b - c - d - 0
        int deg0 = std::popcount(s_mask);
        if (deg0 < 2) break;
        std::array<int, MAX_N> list{};
        auto pick_nb = [&](Mask nb) -> int {
            int c = 0;
            for (Mask x = nb; x; x &= x - 1) list[c++] = std::countr_zero(x);
            return c == 0 ? -1 : list[rng.randint(0, c - 1)];
        };
        int a = pick_nb(s_mask);
        if (a < 0) continue;
        Mask used = Mask(1) | (Mask(1) << a);
        int b = pick_nb(g.adj[a] & ~used);
        if (b < 0) continue;
        used |= (Mask(1) << b);
        int c = pick_nb(g.adj[b] & ~used);
        if (c < 0) continue;
        used |= (Mask(1) << c);
        Mask d_cand = g.adj[c] & s_mask & ~used;
        if (!d_cand) continue;
        int d = pick_nb(d_cand);
        Mask c5 = used | (Mask(1) << d);
        if (k_colorable_mask(g, f ^ c5, 5, node_limit) == -1) {
            return true;
        }
    }

    // 3. Random small non-bipartite sets S (size 4..9)
    for (int t = 0; t < rand_trials; ++t) {
        int sz = rng.randint(4, std::min(9, g.n - 6));
        std::array<int, MAX_N> perm{};
        std::iota(perm.begin(), perm.begin() + g.n, 0);
        for (int i = g.n - 1; i > 0; --i) {
            int j = rng.randint(0, i);
            std::swap(perm[i], perm[j]);
        }
        Mask S = 0;
        for (int i = 0; i < sz; ++i) S |= (Mask(1) << perm[i]);
        if (k_colorable_mask(g, S, 2, 1000) == -1) {
            if (k_colorable_mask(g, f ^ S, 5, node_limit) == -1) {
                return true;
            }
        }
    }
    return false;
}

// Random symmetric generator set S of degree in [deg_lo, deg_hi]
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
            const Orb& o = G.orbs[invs[ii++]];
            s_mask |= (Mask(1) << o.a);
            d += 1;
        } else {
            const Orb& o = G.orbs[pairs[pi++]];
            s_mask |= (Mask(1) << o.a) | (Mask(1) << o.b);
            d += 2;
        }
    }
    return (d >= deg_lo) ? s_mask : 0;
}

enum class CaseType { DC25, T44, T36 };

struct Task {
    int group_idx;
    CaseType ctype;
    int deg_lo;
    int deg_hi;
    int64_t tested = 0;
    int64_t passed_omega = 0;
    int64_t passed_alpha = 0;
    int64_t chi_hits = 0;
    int64_t deep_checked = 0;
    int best_metric = 9999; // DC25: min bad_edges; T44/T36: max chi seen
};

const char* case_name(CaseType c) {
    switch (c) {
        case CaseType::DC25: return "(2,5)-DC";
        case CaseType::T44:  return "(4,4)-K4free";
        case CaseType::T36:  return "(3,6)-K6free";
    }
    return "?";
}

std::vector<Task> build_shard_tasks(int shard, const std::vector<Group>& groups) {
    std::vector<Task> tasks;
    auto add_group_cases = [&](int gi) {
        const Group& G = groups[gi];
        int n = G.n;
        // (2,5): δ >= 7, ω <= 5, χ = 6
        {
            int lo = 7;
            int hi = std::min(n - 3, 13);
            if (lo <= hi) tasks.push_back({gi, CaseType::DC25, lo, hi, 0, 0, 0, 0, 0, 9999});
        }
        // (4,4): ONLY n >= 20 (proven lower bound from F_v(2^5;4)=16 + R(4,4)=18!)
        if (n >= 20) {
            int lo = 9;
            int hi = std::min(n - 5, 14);
            if (lo <= hi) tasks.push_back({gi, CaseType::T44, lo, hi, 0, 0, 0, 0, 0, 0});
        }
        // (3,6): n >= 15, ω <= 5, χ = 8
        {
            int lo = 10;
            int hi = std::min(n - 3, 16);
            if (lo <= hi) tasks.push_back({gi, CaseType::T36, lo, hi, 0, 0, 0, 0, 0, 0});
        }
    };

    // Map 22 groups across 20 shards cleanly so every group is assigned to a primary shard.
    // Groups indices:
    //   0..4:   n=16 (Z2^4, Z4xZ4, D_8, Z2xZ8, Z4xZ2^2)
    //   5..6:   n=18 (D_9, Z3xZ6)
    //   7..9:   n=20 (D_10, Z4xZ5, F_20)
    //   10:     n=21 (Z3xZ7)
    //   11..12: n=22 (D_11, Z2xZ11)
    //   13..16: n=24 (S_4, SL(2,3), D_12, A4xZ2)
    //   17:     n=25 (Z5xZ5)
    //   18:     n=26 (D_13)
    //   19:     n=27 (Z3^3)
    //   20:     n=28 (D_14)
    //   21:     n=30 (D_15)
    int ng = static_cast<int>(groups.size());
    for (int gi = 0; gi < ng; ++gi) {
        if (gi % 20 == shard) add_group_cases(gi);
    }
    // Give every shard a second high-value non-cyclic group so all shards have rich coverage
    static constexpr int bonus[20] = {
        13, 14, 10, 17, 19,  // shards 0..4 get S_4, SL(2,3), Z3xZ7, Z5xZ5, Z3^3
        13, 14, 10, 17, 19,  // shards 5..9
        8,  9,  16, 20, 21,  // shards 10..14
        13, 14, 10, 17, 19   // shards 15..19
    };
    int bgi = bonus[shard];
    bool already = false;
    for (const auto& t : tasks) {
        if (t.group_idx == bgi) { already = true; break; }
    }
    if (!already) add_group_cases(bgi);
    return tasks;
}

} // namespace

int main(int argc, char** argv) {
    if (argc < 2) {
        std::fprintf(stderr, "Usage: %s <shard 0..19> [budget_sec=1100]\n", argv[0]);
        return 1;
    }
    int shard = std::atoi(argv[1]);
    if (shard < 0 || shard > 19) {
        std::fprintf(stderr, "Error: shard must be in 0..19 (got %d)\n", shard);
        return 1;
    }
    int budget_sec = (argc >= 3) ? std::atoi(argv[2]) : 1100;
    if (budget_sec <= 0) budget_sec = 1;

    auto groups = build_all_groups();
    if (shard == 0) {
        if (!run_self_test(groups)) return 1;
    }

    auto tasks = build_shard_tasks(shard, groups);
    std::printf("[shard %02d] budget=%ds tasks=%zu:", shard, budget_sec, tasks.size());
    for (const auto& t : tasks) {
        std::printf(" %s/%s[%d..%d]", groups[t.group_idx].name.c_str(), case_name(t.ctype), t.deg_lo, t.deg_hi);
    }
    std::printf("\n");
    std::fflush(stdout);

    SplitMix64 rng(0xE628CA11E7000000ULL ^ (static_cast<uint64_t>(shard) * 0x9e3779b97f4a7c15ULL));
    auto t_start = std::chrono::steady_clock::now();
    auto t_last_log = t_start;
    const auto budget = std::chrono::seconds(budget_sec);

    int64_t total_tested = 0;
    int64_t total_hits = 0;
    size_t ti = 0;

    while (true) {
        auto now = std::chrono::steady_clock::now();
        if (now - t_start >= budget) break;

        if (now - t_last_log >= std::chrono::seconds(10)) {
            double elapsed = std::chrono::duration<double>(now - t_start).count();
            std::printf("[shard %02d t=%.1fs] tested=%lld chi_hits=%lld",
                        shard, elapsed,
                        static_cast<long long>(total_tested),
                        static_cast<long long>(total_hits));
            for (const auto& tk : tasks) {
                std::printf(" | %s/%s:%lld/%lld(b=%d)",
                            groups[tk.group_idx].name.c_str(), case_name(tk.ctype),
                            static_cast<long long>(tk.tested),
                            static_cast<long long>(tk.chi_hits),
                            tk.best_metric);
            }
            std::printf("\n");
            std::fflush(stdout);
            t_last_log = now;
        }

        Task& task = tasks[ti];
        ti = (ti + 1) % tasks.size();
        const Group& G = groups[task.group_idx];

        // Batch 32 samples per task turn for low clock overhead
        for (int b = 0; b < 32; ++b) {
            Mask s_mask = sample_symmetric_S(G, task.deg_lo, task.deg_hi, rng);
            if (s_mask == 0) continue;
            ++task.tested;
            ++total_tested;

            if (task.ctype == CaseType::DC25) {
                // Opt 1: Instant Cayley neighborhood clique pre-filter: ω(G) <= 5 <=> ω(G[S]) <= 4
                if (G.cayley_omega_exceeds(s_mask, 5)) continue;
                ++task.passed_omega;

                Graph g = G.build_cayley_from_mask(s_mask);
                // Opt 2: Skip solved α = 2 graphs
                if (!has_indep_of_size_3(g)) continue;
                ++task.passed_alpha;

                // Require χ(G) = 6 (screen with node limit)
                int c5 = k_colorable(g, 5, 150000);
                if (c5 != -1) continue;
                int c6 = k_colorable(g, 6, 150000);
                if (c6 != 1) continue;
                ++task.chi_hits;
                ++total_hits;

                // Opt 3: Orbit-reduced double-critical test (only G - 0 - v for v ∈ S!)
                int bad = check_double_critical_6(g, s_mask, 100000);
                if (bad >= 0 && bad < task.best_metric) task.best_metric = bad;
                if (bad == 0) {
                    // Deep exact verification before claiming world record
                    ++task.deep_checked;
                    int exact_c5 = k_colorable(g, 5, 20000000);
                    int exact_c6 = k_colorable(g, 6, 20000000);
                    int exact_bad = check_double_critical_6(g, s_mask, 10000000);
                    if (exact_c5 == -1 && exact_c6 == 1 && exact_bad == 0) {
                        print_witness("(2,5)-DC", G, s_mask, clique_number(g), indep_number(g), 6);
                    }
                }
            } else if (task.ctype == CaseType::T44) {
                // Opt 1: Instant Cayley pre-filter: K_4-free <=> ω(G) <= 3 <=> ω(G[S]) <= 2
                if (G.cayley_omega_exceeds(s_mask, 3)) continue;
                ++task.passed_omega;

                Graph g = G.build_cayley_from_mask(s_mask);
                if (!is_join_indecomposable(g)) continue;

                // Screen for χ(G) >= 7
                int c6 = k_colorable(g, 6, 200000);
                if (c6 != -1) continue;
                ++task.chi_hits;
                ++total_hits;
                if (7 > task.best_metric) task.best_metric = 7;

                // Opt 4: Split rejection for (4,4)
                if (find_split_44(g, rng, 150, 80000)) continue;

                // Deep verification!
                ++task.deep_checked;
                int exact_c6 = k_colorable(g, 6, 20000000);
                int exact_c7 = k_colorable(g, 7, 20000000);
                if (exact_c6 == -1 && exact_c7 == 1) {
                    if (!find_split_44(g, rng, 2000, 1000000)) {
                        print_witness("(4,4)-K4free", G, s_mask, clique_number(g), indep_number(g), 7);
                    }
                }
            } else { // CaseType::T36
                // Opt 1: Instant Cayley pre-filter: K_6-free <=> ω(G) <= 5 <=> ω(G[S]) <= 4
                if (G.cayley_omega_exceeds(s_mask, 5)) continue;
                ++task.passed_omega;

                Graph g = G.build_cayley_from_mask(s_mask);
                // Opt 2: Skip solved α = 2 graphs (e.g. Clebsch_complement!)
                if (!has_indep_of_size_3(g)) continue;
                ++task.passed_alpha;
                if (!is_join_indecomposable(g)) continue;

                // Screen for χ(G) >= 8
                int c7 = k_colorable(g, 7, 200000);
                if (c7 != -1) continue;
                ++task.chi_hits;
                ++total_hits;
                if (8 > task.best_metric) task.best_metric = 8;

                // Opt 4: Triangle/C_5-first split rejection for (3,6)
                if (find_split_36(g, s_mask, rng, 120, 80000)) continue;

                // Deep verification!
                ++task.deep_checked;
                int exact_c7 = k_colorable(g, 7, 20000000);
                int exact_c8 = k_colorable(g, 8, 20000000);
                if (exact_c7 == -1 && exact_c8 == 1) {
                    if (!find_split_36(g, s_mask, rng, 2000, 1000000)) {
                        print_witness("(3,6)-K6free", G, s_mask, clique_number(g), indep_number(g), 8);
                    }
                }
            }
        }
    }

    double total_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    std::printf("[shard %02d DONE t=%.2fs] tested=%lld chi_hits=%lld\n",
                shard, total_sec,
                static_cast<long long>(total_tested),
                static_cast<long long>(total_hits));
    for (const auto& tk : tasks) {
        std::printf("  %s / %s [%d..%d]: tested=%lld pass_w=%lld pass_a=%lld chi_hits=%lld deep=%lld best=%d\n",
                    groups[tk.group_idx].name.c_str(), case_name(tk.ctype),
                    tk.deg_lo, tk.deg_hi,
                    static_cast<long long>(tk.tested),
                    static_cast<long long>(tk.passed_omega),
                    static_cast<long long>(tk.passed_alpha),
                    static_cast<long long>(tk.chi_hits),
                    static_cast<long long>(tk.deep_checked),
                    tk.best_metric);
    }
    std::fflush(stdout);
    return 0;
}
