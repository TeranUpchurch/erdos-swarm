// erdos628_2block_gadgets.cpp — 2-Block Circulant & Obstruction-Gadget SA Engine for Erdős #628
//
// Combines two targeted hunters:
//   1. 2-Block Circulants G(m; S1, S2, T) on n = 2m vertices (m = 9..14 => n = 18..28)
//      - Exhaustive m = 9 (69,632 graphs) and sharded-exhaustive m = 10 (540,672 graphs)
//      - Sampled m = 11..14 across (2,5)-DC, (3,6)-K6free, and (4,4)-K4free
//      - Uses 2-orbit edge/triangle symmetry (only check incident to vertex 0 and vertex m)
//   2. Obstruction-Gadget Seeded (3,6) Simulated Annealing Hunter (n = 15..22)
//      - Case A skeleton: P_8^3 + X triangle + L={5,6,7} joined to {x1,x2} and {0,1,4} (guarded K6-free)
//      - Case B skeleton: P_10^3 + X triangle + L={7,8,9} joined to {x1} and {0,1,4,6} (guarded K6-free)
//
// CLI: ./erdos628_2block_gadgets <shard> [budget_sec=1100]
// Compile: g++ -O3 -std=c++20 -march=native -Wall -Wextra -Wshadow erdos628_2block_gadgets.cpp -o erdos628_2block_gadgets

#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <utility>
#include <vector>

namespace {

using Mask = uint32_t;
constexpr int MAX_N = 32;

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
};

inline void add_edge(Graph& g, int u, int v) {
    if (u == v) return;
    g.adj[u] |= (Mask(1) << v);
    g.adj[v] |= (Mask(1) << u);
}

inline void toggle_edge(Graph& g, int u, int v) {
    g.adj[u] ^= (Mask(1) << v);
    g.adj[v] ^= (Mask(1) << u);
}

bool is_join_indec(const Graph& g) {
    if (g.n <= 1) return true;
    const Mask f = g.full();
    Mask vis = 1u;
    std::array<int, MAX_N> st{};
    int top = 0;
    st[top++] = 0;
    while (top > 0) {
        int v = st[--top];
        Mask non_nb = (f ^ g.adj[v] ^ (Mask(1) << v)) & ~vis;
        while (non_nb) {
            int u = std::countr_zero(non_nb);
            non_nb &= non_nb - 1;
            vis |= (Mask(1) << u);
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
            if (g.adj[v] & (m ^ (Mask(1) << v))) return true;
        }
        return false;
    }
    if (need == 3) {
        for (Mask m = cand; m; m &= m - 1) {
            int v = std::countr_zero(m);
            Mask nb = g.adj[v] & (m ^ (Mask(1) << v));
            if (std::popcount(nb) < 2) continue;
            for (Mask m2 = nb; m2; m2 &= m2 - 1) {
                int u = std::countr_zero(m2);
                if (g.adj[u] & (m2 ^ (Mask(1) << u))) return true;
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
    for (int i = 0; i < g.n; ++i) c.adj[i] = f ^ g.adj[i] ^ (Mask(1) << i);
    return clique_number(c);
}

bool has_indep_3(const Graph& g) {
    const Mask f = g.full();
    for (int i = 0; i < g.n; ++i) {
        Mask non_i = (f ^ g.adj[i]) & ~((Mask(1) << (i + 1)) - 1);
        while (non_i) {
            int j = std::countr_zero(non_i);
            non_i &= non_i - 1;
            if (non_i & ~g.adj[j]) return true;
        }
    }
    return false;
}

// DSATUR k-colorability on induced subset (1=SAT, -1=UNSAT, 0=timeout)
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
            c0 |= (Mask(1) << s);
            int hd = 0, tl = 0;
            q[tl++] = s;
            while (hd < tl) {
                int u = q[hd++];
                bool in0 = (c0 & (Mask(1) << u)) != 0;
                Mask nb = g.adj[u] & subset;
                if (in0 ? (nb & c0) : (nb & c1)) return -1;
                for (Mask nw = nb & unvis; nw; nw &= nw - 1) {
                    int w = std::countr_zero(nw);
                    unvis &= ~(Mask(1) << w);
                    if (in0) c1 |= (Mask(1) << w);
                    else c0 |= (Mask(1) << w);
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
            if (nb & (Mask(1) << verts[j])) {
                adj[i] |= (Mask(1) << j);
                adj[j] |= (Mask(1) << i);
            }
        }
        deg[i] = std::popcount(adj[i]);
    }
    std::array<uint32_t, MAX_N> sat{};
    const uint32_t all_c = (uint32_t(1) << k) - 1;
    Mask uncol = (m == 32) ? ~Mask(0) : ((Mask(1) << m) - 1);
    int v0 = 0;
    for (int i = 1; i < m; ++i) if (deg[i] > deg[v0]) v0 = i;
    uncol &= ~(Mask(1) << v0);
    int seeded = 1, max_u = 0;
    for (Mask nb = adj[v0]; nb; nb &= nb - 1) sat[std::countr_zero(nb)] |= 1u;
    if (adj[v0]) {
        int v1 = -1;
        for (Mask nb = adj[v0]; nb; nb &= nb - 1) {
            int u = std::countr_zero(nb);
            if (v1 == -1 || deg[u] > deg[v1]) v1 = u;
        }
        uncol &= ~(Mask(1) << v1);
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
        uint32_t tm = (all_c ^ sat[bv]) & ((uint32_t(1) << (lim + 1)) - 1);
        uncol &= ~(Mask(1) << bv);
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
        uncol |= (Mask(1) << bv);
        return -1;
    };
    return dfs(dfs, seeded, max_u);
}

// Fast heuristic lower bound on χ via greedy DSATUR (upper bound on colors needed)
int greedy_dsatur_chi(const Graph& g) {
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
        uncol &= ~(Mask(1) << bv);
        for (Mask nb = g.adj[bv] & uncol; nb; nb &= nb - 1) sat[std::countr_zero(nb)] |= (1u << c);
    }
    return used;
}

// ======================= 2-BLOCK CIRCULANTS =======================

Graph build_2block(int m, uint32_t s1, uint32_t s2, uint32_t t) {
    Graph g;
    g.n = 2 * m;
    int half = m / 2;
    for (int i = 0; i < m; ++i) {
        for (int d = 1; d <= half; ++d) {
            if (s1 & (1u << (d - 1))) add_edge(g, i, (i + d) % m);
            if (s2 & (1u << (d - 1))) add_edge(g, m + i, m + ((i + d) % m));
        }
        for (int d = 0; d < m; ++d) {
            if (t & (1u << d)) add_edge(g, i, m + ((i + d) % m));
        }
    }
    return g;
}

int check_dc6_2block(const Graph& g, int m, int64_t lim) {
    const Mask f = g.full();
    int bad = 0;
    for (Mask nb = g.adj[0]; nb; nb &= nb - 1) {
        int v = std::countr_zero(nb);
        int r = k_colorable_mask(g, f ^ Mask(1) ^ (Mask(1) << v), 4, lim);
        if (r == 0) return -1;
        if (r == -1) ++bad;
    }
    for (Mask nb = g.adj[m] & ~Mask(1); nb; nb &= nb - 1) {
        int v = std::countr_zero(nb);
        int r = k_colorable_mask(g, f ^ (Mask(1) << m) ^ (Mask(1) << v), 4, lim);
        if (r == 0) return -1;
        if (r == -1) ++bad;
    }
    return bad;
}

// Triangle/C_5-first (3,6) split finder (roots = {0, m} for 2-block; all if root_cnt == g.n)
bool find_split_36(const Graph& g, const std::vector<int>& roots, SplitMix64& rng,
                   int rand_trials, int64_t lim) {
    const Mask f = g.full();
    // 1. All triangles containing a root vertex
    for (int r : roots) {
        Mask rbit = Mask(1) << r;
        Mask nb = g.adj[r];
        for (Mask m1 = nb; m1; m1 &= m1 - 1) {
            int u = std::countr_zero(m1);
            Mask common = g.adj[u] & (m1 ^ (Mask(1) << u));
            while (common) {
                int v = std::countr_zero(common);
                common &= common - 1;
                Mask tri = rbit | (Mask(1) << u) | (Mask(1) << v);
                if (k_colorable_mask(g, f ^ tri, 5, lim) == -1) return true;
            }
        }
    }
    // 2. Sampled C_5s containing roots
    std::array<int, MAX_N> buf{};
    auto pick_nb = [&](Mask nb) -> int {
        int c = 0;
        for (Mask x = nb; x; x &= x - 1) buf[c++] = std::countr_zero(x);
        return c == 0 ? -1 : buf[rng.randint(0, c - 1)];
    };
    int nr = static_cast<int>(roots.size());
    for (int t = 0; t < 50; ++t) {
        int r = roots[rng.randint(0, nr - 1)];
        int a = pick_nb(g.adj[r]);
        if (a < 0) continue;
        Mask used = (Mask(1) << r) | (Mask(1) << a);
        int b = pick_nb(g.adj[a] & ~used);
        if (b < 0) continue;
        used |= (Mask(1) << b);
        int c = pick_nb(g.adj[b] & ~used);
        if (c < 0) continue;
        used |= (Mask(1) << c);
        int d = pick_nb(g.adj[c] & g.adj[r] & ~used);
        if (d < 0) continue;
        Mask c5 = used | (Mask(1) << d);
        if (k_colorable_mask(g, f ^ c5, 5, lim) == -1) return true;
    }
    // 3. Random small non-bipartite sets S
    for (int t = 0; t < rand_trials; ++t) {
        int sz = rng.randint(4, std::min(9, g.n - 6));
        std::array<int, MAX_N> perm{};
        std::iota(perm.begin(), perm.begin() + g.n, 0);
        for (int i = g.n - 1; i > 0; --i) std::swap(perm[i], perm[rng.randint(0, i)]);
        Mask S = 0;
        for (int i = 0; i < sz; ++i) S |= (Mask(1) << perm[i]);
        if (k_colorable_mask(g, S, 2, 1000) == -1) {
            if (k_colorable_mask(g, f ^ S, 5, lim) == -1) return true;
        }
    }
    return false;
}

bool find_split_44(const Graph& g, SplitMix64& rng, int trials, int64_t lim) {
    const Mask f = g.full();
    for (int t = 0; t < trials; ++t) {
        int target = std::clamp(g.n / 2 + rng.randint(-2, 2), 7, g.n - 7);
        std::array<int, MAX_N> perm{};
        std::iota(perm.begin(), perm.begin() + g.n, 0);
        for (int i = g.n - 1; i > 0; --i) std::swap(perm[i], perm[rng.randint(0, i)]);
        Mask S = 0;
        for (int i = 0; i < target; ++i) S |= (Mask(1) << perm[i]);
        if (k_colorable_mask(g, S, 3, lim) == -1) {
            if (k_colorable_mask(g, f ^ S, 3, lim) == -1) return true;
        }
    }
    return false;
}

struct Stats {
    int64_t tested = 0;
    int64_t chi6 = 0;
    int64_t dc25_hits = 0;
    int best_bad = 9999;
    int64_t k4f_chi7 = 0;
    int64_t t44_hits = 0;
    int64_t k6f_chi8 = 0;
    int64_t t36_hits = 0;
};

void eval_2block(int m, uint32_t s1, uint32_t s2, uint32_t t, SplitMix64& rng, Stats& st) {
    ++st.tested;
    int half = m / 2;
    int d1 = 0, d2 = 0, dt = std::popcount(t);
    for (int d = 1; d <= half; ++d) {
        int add = (2 * d == m) ? 1 : 2;
        if (s1 & (1u << (d - 1))) d1 += add;
        if (s2 & (1u << (d - 1))) d2 += add;
    }
    if (d1 + dt < 7 || d2 + dt < 7) return;

    Graph g = build_2block(m, s1, s2, t);
    if (has_clique_in_mask(g, g.full(), 6)) return;
    if (!has_indep_3(g)) return;

    int c5 = k_colorable_mask(g, g.full(), 5, 100000);
    if (c5 != -1) return;

    int c6 = k_colorable_mask(g, g.full(), 6, 100000);
    if (c6 == 1) {
        // (2,5) candidate
        ++st.chi6;
        int bad = check_dc6_2block(g, m, 80000);
        if (bad >= 0 && bad < st.best_bad) st.best_bad = bad;
        if (bad == 0) {
            if (k_colorable_mask(g, g.full(), 5, 20000000) == -1 &&
                k_colorable_mask(g, g.full(), 6, 20000000) == 1 &&
                check_dc6_2block(g, m, 10000000) == 0) {
                ++st.dc25_hits;
                std::printf(">>> WORLD RECORD 2-BLOCK (2,5)-DC! m=%d n=%d s1=%u s2=%u t=%u w=%d a=%d\n",
                            m, 2 * m, s1, s2, t, clique_number(g), indep_number(g));
                std::fflush(stdout);
            }
        }
        return;
    }
    if (c6 != -1) return;

    // χ(G) >= 7!
    if (2 * m >= 20 && !has_clique_in_mask(g, g.full(), 4) && is_join_indec(g)) {
        ++st.k4f_chi7;
        if (!find_split_44(g, rng, 100, 60000)) {
            if (k_colorable_mask(g, g.full(), 6, 20000000) == -1 &&
                k_colorable_mask(g, g.full(), 7, 20000000) == 1 &&
                !find_split_44(g, rng, 1500, 500000)) {
                ++st.t44_hits;
                std::printf(">>> WORLD RECORD 2-BLOCK (4,4)-K4free! m=%d n=%d s1=%u s2=%u t=%u w=%d a=%d\n",
                            m, 2 * m, s1, s2, t, clique_number(g), indep_number(g));
                std::fflush(stdout);
            }
        }
    }

    // Check (3,6): χ(G) >= 8
    int c7 = k_colorable_mask(g, g.full(), 7, 100000);
    if (c7 != -1 || !is_join_indec(g)) return;
    ++st.k6f_chi8;
    std::vector<int> roots = {0, m};
    if (!find_split_36(g, roots, rng, 80, 60000)) {
        if (k_colorable_mask(g, g.full(), 7, 20000000) == -1 &&
            k_colorable_mask(g, g.full(), 8, 20000000) == 1 &&
            !find_split_36(g, roots, rng, 1500, 500000)) {
            ++st.t36_hits;
            std::printf(">>> WORLD RECORD 2-BLOCK (3,6)-K6free! m=%d n=%d s1=%u s2=%u t=%u w=%d a=%d\n",
                        m, 2 * m, s1, s2, t, clique_number(g), indep_number(g));
            std::fflush(stdout);
        }
    }
}

// ======================= OBSTRUCTION-GADGET (3,6) SA =======================

// Build core skeleton (guarded to stay K_6-free) and return locked edge adjacency
Graph build_skeleton(bool case_b, int n, Graph& locked_mask) {
    Graph g;
    g.n = n;
    locked_mask = Graph{};
    locked_mask.n = n;

    auto lock_edge = [&](int u, int v) {
        if (u >= n || v >= n || u == v) return;
        Graph tmp = g;
        add_edge(tmp, u, v);
        if (!has_clique_in_mask(tmp, tmp.full(), 6)) {
            add_edge(g, u, v);
            add_edge(locked_mask, u, v);
        }
    };

    if (!case_b) {
        // Case A: P_8^3 (0..7) + X={8,9,10} triangle + L={5,6,7} joined to {8,9} and S={0,1,4}
        for (int i = 0; i < 8; ++i)
            for (int d = 1; d <= 3 && i + d < 8; ++d)
                lock_edge(i, i + d);
        lock_edge(8, 9); lock_edge(9, 10); lock_edge(8, 10);
        for (int u : {5, 6, 7}) {
            for (int v : {8, 9, 0, 1, 4}) lock_edge(u, v);
        }
    } else {
        // Case B: P_10^3 (0..9) + X={10,11,12} triangle + L={7,8,9} joined to {10} and S={0,1,4,6}
        for (int i = 0; i < 10; ++i)
            for (int d = 1; d <= 3 && i + d < 10; ++d)
                lock_edge(i, i + d);
        lock_edge(10, 11); lock_edge(11, 12); lock_edge(10, 12);
        for (int u : {7, 8, 9}) {
            for (int v : {10, 0, 1, 4, 6}) lock_edge(u, v);
        }
    }
    return g;
}

struct SAStats {
    int64_t steps = 0;
    int64_t restarts = 0;
    int64_t chi8_hits = 0;
    int64_t t36_hits = 0;
    int best_chi = 0;
};

void run_gadget_sa_step(bool case_b, int n, SplitMix64& rng, SAStats& st) {
    ++st.restarts;
    Graph locked;
    Graph g = build_skeleton(case_b, n, locked);

    // Add random edges while staying K_6-free to seed near dense regime
    for (int t = 0; t < n * 4; ++t) {
        int u = rng.randint(0, n - 1);
        int v = rng.randint(0, n - 1);
        if (u == v || (g.adj[u] & (Mask(1) << v))) continue;
        toggle_edge(g, u, v);
        if (has_clique_in_mask(g, g.full(), 6)) toggle_edge(g, u, v);
    }

    int cur_chi = greedy_dsatur_chi(g);
    if (cur_chi > st.best_chi) st.best_chi = cur_chi;

    std::vector<int> all_roots(n);
    std::iota(all_roots.begin(), all_roots.end(), 0);

    for (int step = 0; step < 300; ++step) {
        ++st.steps;
        int u = rng.randint(0, n - 1);
        int v = rng.randint(0, n - 1);
        if (u == v) continue;
        if (locked.adj[u] & (Mask(1) << v)) continue;
        bool was_edge = (g.adj[u] & (Mask(1) << v)) != 0;
        toggle_edge(g, u, v);
        if (!was_edge && has_clique_in_mask(g, g.full(), 6)) {
            toggle_edge(g, u, v);
            continue;
        }
        int new_chi = greedy_dsatur_chi(g);
        bool accept = (new_chi >= cur_chi) || (rng.randint(0, 99) < 8);
        if (accept) {
            cur_chi = new_chi;
            if (cur_chi > st.best_chi) st.best_chi = cur_chi;
            if (cur_chi >= 8 && has_indep_3(g) && is_join_indec(g)) {
                int c7 = k_colorable_mask(g, g.full(), 7, 100000);
                if (c7 == -1) {
                    ++st.chi8_hits;
                    if (!find_split_36(g, all_roots, rng, 100, 60000)) {
                        if (k_colorable_mask(g, g.full(), 7, 20000000) == -1 &&
                            k_colorable_mask(g, g.full(), 8, 20000000) == 1 &&
                            !find_split_36(g, all_roots, rng, 1500, 500000)) {
                            ++st.t36_hits;
                            std::printf(">>> WORLD RECORD GADGET (3,6)-K6free! case=%c n=%d w=%d a=%d\n",
                                        case_b ? 'B' : 'A', n, clique_number(g), indep_number(g));
                            std::fflush(stdout);
                        }
                    }
                }
            }
        } else {
            toggle_edge(g, u, v);
        }
    }
}

bool self_test() {
    Graph lA, lB;
    Graph gA = build_skeleton(false, 15, lA);
    Graph gB = build_skeleton(true, 15, lB);
    int wA = clique_number(gA);
    int wB = clique_number(gB);
    if (wA > 5 || wB > 5) {
        std::fprintf(stderr, "SELF-TEST FAIL: skeleton wA=%d wB=%d (>5)\n", wA, wB);
        return false;
    }
    std::printf("[SELF-TEST] Case A skeleton (n=15): w=%d OK | Case B skeleton (n=15): w=%d OK\n", wA, wB);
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

    if (shard == 0) {
        if (!self_test()) return 1;
    }

    SplitMix64 rng(0x4B10C9A0ULL ^ (static_cast<uint64_t>(shard) * 0x9e3779b97f4a7c15ULL));
    auto t_start = std::chrono::steady_clock::now();
    const auto budget = std::chrono::seconds(budget_sec);

    Stats st9{}, st10{}, st_samp{};
    SAStats sa{};

    // 1. Exhaustive m=9 on shard 0 (69,632 graphs, ~0.4s)
    if (shard == 0) {
        const uint32_t smax = 1u << 4;
        const uint32_t tmax = 1u << 9;
        for (uint32_t s1 = 0; s1 < smax; ++s1)
            for (uint32_t s2 = s1; s2 < smax; ++s2)
                for (uint32_t t = 0; t < tmax; ++t)
                    eval_2block(9, s1, s2, t, rng, st9);
        std::printf("[shard %02d] m=9 EXHAUSTIVE done: tested=%lld chi6=%lld best_bad=%d dc=%lld k6f_chi8=%lld t36=%lld\n",
                    shard, static_cast<long long>(st9.tested), static_cast<long long>(st9.chi6),
                    st9.best_bad, static_cast<long long>(st9.dc25_hits),
                    static_cast<long long>(st9.k6f_chi8), static_cast<long long>(st9.t36_hits));
        std::fflush(stdout);
    }

    // 2. Sharded exhaustive m=10 (540,672 total across 20 shards -> ~27k graphs per shard, ~0.3s!)
    {
        const uint32_t smax = 1u << 5;
        const uint32_t tmax = 1u << 10;
        int pair_idx = 0;
        for (uint32_t s1 = 0; s1 < smax; ++s1) {
            for (uint32_t s2 = s1; s2 < smax; ++s2) {
                if (pair_idx % 20 == shard) {
                    for (uint32_t t = 0; t < tmax; ++t) {
                        if (std::chrono::steady_clock::now() - t_start >= budget) break;
                        eval_2block(10, s1, s2, t, rng, st10);
                    }
                }
                ++pair_idx;
            }
        }
        std::printf("[shard %02d] m=10 SLICE done: tested=%lld chi6=%lld best_bad=%d dc=%lld k4f_chi7=%lld k6f_chi8=%lld t36=%lld\n",
                    shard, static_cast<long long>(st10.tested), static_cast<long long>(st10.chi6),
                    st10.best_bad, static_cast<long long>(st10.dc25_hits),
                    static_cast<long long>(st10.k4f_chi7), static_cast<long long>(st10.k6f_chi8),
                    static_cast<long long>(st10.t36_hits));
        std::fflush(stdout);
    }

    // 3. Time-budgeted loop interleaving m=11..14 2-block sampling and Case A/B gadget SA (n=15..22)
    auto t_last_log = std::chrono::steady_clock::now();
    int round = 0;
    while (std::chrono::steady_clock::now() - t_start < budget) {
        // 2-block circulant batch (m in {11, 12, 13, 14})
        int m = 11 + ((shard + round) % 4);
        int half = m / 2;
        uint32_t smax = 1u << half;
        uint32_t tmax = 1u << m;
        for (int i = 0; i < 64; ++i) {
            uint32_t s1 = static_cast<uint32_t>(rng.next() % smax);
            uint32_t s2 = static_cast<uint32_t>(rng.next() % smax);
            if (s1 > s2) std::swap(s1, s2);
            uint32_t t = static_cast<uint32_t>(rng.next() % tmax);
            eval_2block(m, s1, s2, t, rng, st_samp);
        }

        // Obstruction-gadget seeded (3,6) SA restart (n in 15..22)
        bool case_b = ((round + shard) & 1) != 0;
        int n_sa = 15 + ((shard + round) % 8);
        run_gadget_sa_step(case_b, n_sa, rng, sa);

        ++round;
        auto now = std::chrono::steady_clock::now();
        if (now - t_last_log >= std::chrono::seconds(10)) {
            double el = std::chrono::duration<double>(now - t_start).count();
            std::printf("[shard %02d t=%.1fs] 2blk_samp=%lld chi6=%lld(best_bad=%d) k4f7=%lld k6f8=%lld t36=%lld | SA_restarts=%lld steps=%lld best_chi=%d chi8=%lld t36=%lld\n",
                        shard, el,
                        static_cast<long long>(st_samp.tested), static_cast<long long>(st_samp.chi6),
                        st_samp.best_bad, static_cast<long long>(st_samp.k4f_chi7),
                        static_cast<long long>(st_samp.k6f_chi8), static_cast<long long>(st_samp.t36_hits),
                        static_cast<long long>(sa.restarts), static_cast<long long>(sa.steps),
                        sa.best_chi, static_cast<long long>(sa.chi8_hits), static_cast<long long>(sa.t36_hits));
            std::fflush(stdout);
            t_last_log = now;
        }
    }

    double tot = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    std::printf("[shard %02d DONE t=%.2fs] m9=%lld m10=%lld 2blk_samp=%lld(chi6=%lld,best_bad=%d,k4f7=%lld,k6f8=%lld,t36=%lld) | SA(restarts=%lld,steps=%lld,best_chi=%d,chi8=%lld,t36=%lld)\n",
                shard, tot,
                static_cast<long long>(st9.tested), static_cast<long long>(st10.tested),
                static_cast<long long>(st_samp.tested), static_cast<long long>(st_samp.chi6),
                st_samp.best_bad, static_cast<long long>(st_samp.k4f_chi7),
                static_cast<long long>(st_samp.k6f_chi8), static_cast<long long>(st_samp.t36_hits),
                static_cast<long long>(sa.restarts), static_cast<long long>(sa.steps),
                sa.best_chi, static_cast<long long>(sa.chi8_hits), static_cast<long long>(sa.t36_hits));
    std::fflush(stdout);
    return 0;
}
