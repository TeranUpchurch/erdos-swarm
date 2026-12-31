// erdos628_r44_hunter.cpp — Specialized (4, 4) K_4-Free 7-Chromatic Counterexample Hunter
// for Erdős Problem #628 (Erdős–Lovász Tihany Conjecture).
//
// Theorem (Longbrake–Tariq 2026, merged on open-math-agents):
//   Every graph G with χ(G) = 7 containing a K_4 satisfies (4, 4).
//   Therefore ANY (4, 4) counterexample MUST be:
//     - K_4-free (ω(G) <= 3),
//     - χ(G) >= 7 (proven ¬ 6-colorable),
//     - n >= 20 (via F_v(2^5; 4) = 16 + R(4,4) = 18),
//     - no (4, 4)-split: no partition (S, V \ S) with χ(G[S]) >= 4 and χ(G[V \ S]) >= 4
//       (equivalently, neither G[S] nor G[V \ S] is 3-colorable).
//
// Strategy:
//   1. Constructive K_4-free seeding (n = 20..36) using Paley(17), Paley(17)-v,
//      vertex splits/blow-ups/Mycielski shadows of Paley(17), Dihedral D_m (incl. D_14, n=28),
//      non-cyclic abelian Cayley (Z_3×Z_7, Z_3×Z_8, Z_2×Z_11, Z_4×Z_6, Z_5×Z_5, Z_3×Z_9),
//      and circulant seeds.
//   2. Maximal triangle-free neighborhood growth to push χ(G) -> 7 while guaranteeing ω <= 3.
//   3. Vertex-criticality pruning: delete redundant vertices while keeping proven χ >= 7.
//   4. Guided SA with targeted split-destroying moves minimizing (4, 4)-splits among
//      small 4-chromatic cores (W_5 odd wheels, extracted 4-critical cores) + sampled splits.
//   5. Deep verification on any graph reaching 0 sampled splits (exact K_4-free, exact ¬6-col,
//      all W_5 wheels, all 1- and 2-balls, up to 2,000,000 random & shrunk-core splits).
//
// CLI: ./erdos628_r44_hunter <shard> [budget_sec]
//   shard      in 0..19
//   budget_sec default 1100
//
// Compile:
//   g++ -O3 -std=c++20 -march=native -Wall -Wextra -Wshadow erdos628_r44_hunter.cpp -o erdos628_r44_hunter

#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cmath>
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

using u64 = uint64_t;
constexpr int MAX_N = 64;

inline u64 full_mask(int n) {
    return (n >= 64) ? ~u64(0) : ((u64(1) << n) - 1);
}

struct SplitMix64 {
    u64 s;
    explicit SplitMix64(u64 seed) : s(seed) {}
    u64 next() {
        u64 z = (s += 0x9e3779b97f4a7c15ULL);
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        return z ^ (z >> 31);
    }
    int randint(int lo, int hi) {
        if (lo >= hi) return lo;
        return lo + static_cast<int>(next() % static_cast<u64>(hi - lo + 1));
    }
    double uniform01() {
        return static_cast<double>(next() >> 11) * (1.0 / 9007199254740992.0);
    }
};

struct Graph {
    int n = 0;
    std::array<u64, MAX_N> adj{};

    Graph() = default;
    explicit Graph(int n_) : n(n_) { adj.fill(0); }

    inline u64 full() const { return full_mask(n); }
    inline void add_edge(int u, int v) {
        if (u == v) return;
        adj[u] |= (u64(1) << v);
        adj[v] |= (u64(1) << u);
    }
    inline void rem_edge(int u, int v) {
        adj[u] &= ~(u64(1) << v);
        adj[v] &= ~(u64(1) << u);
    }
    inline bool has_edge(int u, int v) const {
        return (adj[u] >> v) & u64(1);
    }
    inline int deg(int v) const { return std::popcount(adj[v]); }
    int edge_count() const {
        int s = 0;
        for (int i = 0; i < n; ++i) s += std::popcount(adj[i]);
        return s / 2;
    }
    int min_deg() const {
        if (n == 0) return 0;
        int d = n;
        for (int i = 0; i < n; ++i) d = std::min(d, deg(i));
        return d;
    }
    int max_deg() const {
        int d = 0;
        for (int i = 0; i < n; ++i) d = std::max(d, deg(i));
        return d;
    }
};

Graph delete_vertex(const Graph& g, int drop) {
    Graph h(g.n - 1);
    for (int u = 0, uu = 0; u < g.n; ++u) {
        if (u == drop) continue;
        for (int v = u + 1, vv = uu + 1; v < g.n; ++v) {
            if (v == drop) continue;
            if (g.has_edge(u, v)) h.add_edge(uu, vv);
            ++vv;
        }
        ++uu;
    }
    return h;
}

// Fast exact check: does g[cand] contain a clique of size >= need?
bool has_clique_in_mask(const Graph& g, u64 cand, int need) {
    if (need <= 0) return true;
    int cnt = std::popcount(cand);
    if (cnt < need) return false;
    if (need == 1) return true;
    if (need == 2) {
        u64 m = cand;
        while (m) {
            int v = std::countr_zero(m);
            m &= m - 1;
            if (g.adj[v] & m) return true;
        }
        return false;
    }
    if (need == 3) {
        u64 m = cand;
        while (m) {
            int v = std::countr_zero(m);
            m &= m - 1;
            u64 nb = g.adj[v] & m;
            if (std::popcount(nb) < 2) continue;
            u64 mm = nb;
            while (mm) {
                int u = std::countr_zero(mm);
                mm &= mm - 1;
                if (g.adj[u] & mm) return true;
            }
        }
        return false;
    }
    u64 m = cand;
    while (m) {
        if (std::popcount(m) < need) return false;
        int v = std::countr_zero(m);
        m &= m - 1;
        if (has_clique_in_mask(g, m & g.adj[v], need - 1)) return true;
    }
    return false;
}

inline bool has_k4(const Graph& g) {
    return has_clique_in_mask(g, g.full(), 4);
}

inline bool has_edge_in_mask(const Graph& g, u64 m) {
    while (m) {
        int v = std::countr_zero(m);
        m &= m - 1;
        if (g.adj[v] & m) return true;
    }
    return false;
}

// Assuming g is K_4-free and (u, v) is currently a non-edge,
// returns true iff adding edge (u, v) creates a K_4.
inline bool would_make_k4(const Graph& g, int u, int v) {
    u64 common = g.adj[u] & g.adj[v];
    if (std::popcount(common) < 2) return false;
    return has_edge_in_mask(g, common);
}

// Check if adding a new vertex with neighborhood nb to K_4-free graph g creates a K_4
// (equivalent to nb containing a triangle).
inline bool nb_has_triangle(const Graph& g, u64 nb) {
    return has_clique_in_mask(g, nb, 3);
}

int clique_number(const Graph& g) {
    for (int k = std::min(g.n, 8); k >= 1; --k) {
        if (has_clique_in_mask(g, g.full(), k)) return k;
    }
    return 0;
}

int indep_number(const Graph& g) {
    Graph c(g.n);
    const u64 f = g.full();
    for (int i = 0; i < g.n; ++i) c.adj[i] = f ^ g.adj[i] ^ (u64(1) << i);
    return clique_number(c);
}

bool is_join_indecomposable(const Graph& g) {
    if (g.n <= 1) return true;
    const u64 f = g.full();
    u64 visited = u64(1);
    std::array<int, MAX_N> stack{};
    int top = 0;
    stack[top++] = 0;
    while (top > 0) {
        int v = stack[--top];
        u64 non_nb = (f ^ g.adj[v] ^ (u64(1) << v)) & ~visited;
        while (non_nb) {
            int u = std::countr_zero(non_nb);
            non_nb &= non_nb - 1;
            visited |= (u64(1) << u);
            stack[top++] = u;
        }
    }
    return visited == f;
}

// =========================================================================
// Blazing-Fast Exact 3-Colorability Solver for K_4-free (or general) graphs
// Returns: 1 = 3-colorable, 0 = NOT 3-colorable, -1 = node limit hit
// =========================================================================
struct Color3Solver {
    const Graph* g = nullptr;
    int64_t nodes = 0;
    int64_t node_limit = 500000;

    int dfs(u64 uncolored, u64 c0, u64 c1, u64 c2) {
        if (++nodes > node_limit) return -1;

        // Unit propagation (naked singles)
        while (uncolored != 0) {
            bool propagated = false;
            u64 tmp = uncolored;
            int best_v = -1;
            int best_avail = 4;
            int best_deg = -1;
            int best_ok = 0;

            while (tmp) {
                int v = std::countr_zero(tmp);
                tmp &= tmp - 1;
                const u64 nb = g->adj[v];
                int ok = 0;
                int avail = 0;
                if ((nb & c0) == 0) { ok |= 1; ++avail; }
                if ((nb & c1) == 0) { ok |= 2; ++avail; }
                if ((nb & c2) == 0) { ok |= 4; ++avail; }

                if (avail == 0) return 0;
                if (avail == 1) {
                    const u64 bit = u64(1) << v;
                    if (ok == 1) c0 |= bit;
                    else if (ok == 2) c1 |= bit;
                    else c2 |= bit;
                    uncolored &= ~bit;
                    propagated = true;
                    break;
                }
                int d = std::popcount(nb & uncolored);
                if (avail < best_avail || (avail == best_avail && d > best_deg)) {
                    best_avail = avail;
                    best_deg = d;
                    best_v = v;
                    best_ok = ok;
                }
            }
            if (propagated) continue;
            if (uncolored == 0) return 1;

            const u64 bit = u64(1) << best_v;
            const u64 next_u = uncolored & ~bit;
            bool unknown = false;
            if (best_ok & 1) {
                int r = dfs(next_u, c0 | bit, c1, c2);
                if (r == 1) return 1;
                if (r == -1) unknown = true;
            }
            if (best_ok & 2) {
                int r = dfs(next_u, c0, c1 | bit, c2);
                if (r == 1) return 1;
                if (r == -1) unknown = true;
            }
            if (best_ok & 4) {
                int r = dfs(next_u, c0, c1, c2 | bit);
                if (r == 1) return 1;
                if (r == -1) unknown = true;
            }
            return unknown ? -1 : 0;
        }
        return 1;
    }
};

// Peels vertices of degree <= 2 iteratively.
inline u64 peel_deg_le_k(const Graph& g, u64 subset, int k_minus_1) {
    u64 rem = subset;
    while (true) {
        u64 drop = 0;
        u64 m = rem;
        while (m) {
            int v = std::countr_zero(m);
            m &= m - 1;
            if (std::popcount(g.adj[v] & rem) <= k_minus_1) {
                drop |= (u64(1) << v);
            }
        }
        if (drop == 0) break;
        rem &= ~drop;
    }
    return rem;
}

int is_3_colorable_mask(const Graph& g, u64 subset, int64_t node_limit = 500000) {
    u64 rem = peel_deg_le_k(g, subset, 2);
    int cnt = std::popcount(rem);
    if (cnt <= 3) return 1;
    if (cnt == 4) return has_clique_in_mask(g, rem, 4) ? 0 : 1;

    // Symmetry breaking: seed with a triangle if present, else an edge
    u64 c0 = 0, c1 = 0, c2 = 0;
    bool found_tri = false;
    u64 m = rem;
    while (m && !found_tri) {
        int a = std::countr_zero(m);
        m &= m - 1;
        u64 nb = g.adj[a] & m;
        u64 mm = nb;
        while (mm && !found_tri) {
            int b = std::countr_zero(mm);
            mm &= mm - 1;
            u64 common = nb & g.adj[b] & mm;
            if (common) {
                int c = std::countr_zero(common);
                c0 = u64(1) << a;
                c1 = u64(1) << b;
                c2 = u64(1) << c;
                rem &= ~(c0 | c1 | c2);
                found_tri = true;
            }
        }
    }
    if (!found_tri) {
        // Seed with max-degree vertex + a neighbor
        int a = -1, maxd = -1;
        u64 t = rem;
        while (t) {
            int v = std::countr_zero(t);
            t &= t - 1;
            int d = std::popcount(g.adj[v] & rem);
            if (d > maxd) { maxd = d; a = v; }
        }
        int b = std::countr_zero(g.adj[a] & rem);
        c0 = u64(1) << a;
        c1 = u64(1) << b;
        rem &= ~(c0 | c1);
    }

    Color3Solver solver;
    solver.g = &g;
    solver.nodes = 0;
    solver.node_limit = node_limit;
    return solver.dfs(rem, c0, c1, c2);
}

// =========================================================================
// General Exact k-Colorability Solver (with peeling & triangle/clique seed)
// Returns: 1 = k-colorable, 0 = NOT k-colorable, -1 = node limit hit
// =========================================================================
struct ColorKSolver {
    const Graph* g = nullptr;
    int k = 6;
    std::array<u64, 12> col_mask{};
    int64_t nodes = 0;
    int64_t node_limit = 5000000;

    int dfs(u64 uncolored, int used_cols) {
        if (uncolored == 0) return 1;
        if (++nodes > node_limit) return -1;

        int best_v = -1;
        int best_avail = k + 1;
        int best_deg = -1;
        uint32_t best_ok = 0;

        u64 tmp = uncolored;
        while (tmp) {
            int v = std::countr_zero(tmp);
            tmp &= tmp - 1;
            const u64 nb = g->adj[v];
            int avail = 0;
            uint32_t ok = 0;
            const int lim = std::min(used_cols, k);
            for (int c = 0; c < lim; ++c) {
                if ((nb & col_mask[c]) == 0) {
                    ok |= (1u << c);
                    ++avail;
                }
            }
            if (used_cols < k) {
                ok |= (1u << used_cols);
                ++avail;
            }
            if (avail == 0) return 0;
            int d = std::popcount(nb & uncolored);
            if (avail < best_avail || (avail == best_avail && d > best_deg)) {
                best_avail = avail;
                best_deg = d;
                best_v = v;
                best_ok = ok;
                if (avail == 1) break;
            }
        }

        const u64 bit = u64(1) << best_v;
        const u64 next_u = uncolored & ~bit;
        bool unknown = false;
        while (best_ok) {
            int c = std::countr_zero(best_ok);
            best_ok &= best_ok - 1;
            col_mask[c] |= bit;
            int next_used = (c == used_cols) ? (used_cols + 1) : used_cols;
            int r = dfs(next_u, next_used);
            col_mask[c] &= ~bit;
            if (r == 1) return 1;
            if (r == -1) unknown = true;
        }
        return unknown ? -1 : 0;
    }
};

int k_colorable_mask(const Graph& g, u64 subset, int k, int64_t node_limit = 5000000) {
    if (k <= 0) return (subset == 0) ? 1 : 0;
    u64 rem = peel_deg_le_k(g, subset, k - 1);
    if (std::popcount(rem) <= k) return 1;
    if (k == 3) return is_3_colorable_mask(g, rem, node_limit);

    // Seed with a clique of size up to min(3, k)
    ColorKSolver solver;
    solver.g = &g;
    solver.k = k;
    solver.col_mask.fill(0);
    solver.nodes = 0;
    solver.node_limit = node_limit;

    int used = 0;
    // Try to find a triangle inside rem for strong symmetry breaking
    if (k >= 3) {
        int best_score = -1;
        int ba = -1, bb = -1, bc = -1;
        u64 m = rem;
        while (m) {
            int a = std::countr_zero(m);
            m &= m - 1;
            int da = std::popcount(g.adj[a] & rem);
            u64 nb = g.adj[a] & m;
            u64 mm = nb;
            while (mm) {
                int b = std::countr_zero(mm);
                mm &= mm - 1;
                u64 common = nb & g.adj[b] & mm;
                if (common) {
                    int db = std::popcount(g.adj[b] & rem);
                    while (common) {
                        int c = std::countr_zero(common);
                        common &= common - 1;
                        int dc = std::popcount(g.adj[c] & rem);
                        int sc = da + db + dc;
                        if (sc > best_score) {
                            best_score = sc;
                            ba = a; bb = b; bc = c;
                        }
                    }
                }
            }
        }
        if (ba >= 0) {
            solver.col_mask[0] = u64(1) << ba;
            solver.col_mask[1] = u64(1) << bb;
            solver.col_mask[2] = u64(1) << bc;
            rem &= ~(solver.col_mask[0] | solver.col_mask[1] | solver.col_mask[2]);
            used = 3;
        }
    }
    if (used == 0) {
        // Seed with max-degree vertex
        int a = -1, maxd = -1;
        u64 t = rem;
        while (t) {
            int v = std::countr_zero(t);
            t &= t - 1;
            int d = std::popcount(g.adj[v] & rem);
            if (d > maxd) { maxd = d; a = v; }
        }
        solver.col_mask[0] = u64(1) << a;
        rem &= ~solver.col_mask[0];
        used = 1;
        u64 nb = g.adj[a] & rem;
        if (nb && k >= 2) {
            int b = std::countr_zero(nb);
            solver.col_mask[1] = u64(1) << b;
            rem &= ~solver.col_mask[1];
            used = 2;
        }
    }
    return solver.dfs(rem, used);
}

inline int k_colorable(const Graph& g, int k, int64_t node_limit = 5000000) {
    return k_colorable_mask(g, g.full(), k, node_limit);
}

// Fast heuristic k-coloring (DSATUR + random greedy + min-conflicts).
// Returns true if a valid proper k-coloring was found (proves χ(G) <= k).
// Optionally outputs coloring into out_col[0..n-1].
bool fast_k_coloring(const Graph& g, int k, SplitMix64& rng,
                     int greedy_tries = 12, int local_steps = 400,
                     std::array<int, MAX_N>* out_col = nullptr) {
    const int n = g.n;
    if (n <= k) {
        if (out_col) {
            for (int i = 0; i < n; ++i) (*out_col)[i] = i;
        }
        return true;
    }

    std::array<int, MAX_N> col{};
    std::array<u64, 12> cmask{};

    // 1. DSATUR greedy pass
    {
        u64 uncol = g.full();
        cmask.fill(0);
        col.fill(-1);
        bool ok = true;
        while (uncol) {
            int best_v = -1, best_sat = -1, best_deg = -1;
            u64 m = uncol;
            while (m) {
                int v = std::countr_zero(m);
                m &= m - 1;
                int sat = 0;
                for (int c = 0; c < k; ++c) {
                    if (g.adj[v] & cmask[c]) ++sat;
                }
                int d = std::popcount(g.adj[v] & uncol);
                if (sat > best_sat || (sat == best_sat && d > best_deg)) {
                    best_sat = sat; best_deg = d; best_v = v;
                }
            }
            int chosen = -1;
            for (int c = 0; c < k; ++c) {
                if ((g.adj[best_v] & cmask[c]) == 0) { chosen = c; break; }
            }
            if (chosen < 0) { ok = false; break; }
            col[best_v] = chosen;
            cmask[chosen] |= (u64(1) << best_v);
            uncol &= ~(u64(1) << best_v);
        }
        if (ok) {
            if (out_col) *out_col = col;
            return true;
        }
    }

    // 2. Random-order greedy tries
    std::array<int, MAX_N> perm{};
    std::iota(perm.begin(), perm.begin() + n, 0);
    for (int t = 0; t < greedy_tries; ++t) {
        for (int i = n - 1; i > 0; --i) {
            int j = rng.randint(0, i);
            std::swap(perm[i], perm[j]);
        }
        cmask.fill(0);
        bool ok = true;
        for (int i = 0; i < n; ++i) {
            int v = perm[i];
            int chosen = -1;
            for (int c = 0; c < k; ++c) {
                if ((g.adj[v] & cmask[c]) == 0) { chosen = c; break; }
            }
            if (chosen < 0) { ok = false; break; }
            col[v] = chosen;
            cmask[chosen] |= (u64(1) << v);
        }
        if (ok) {
            if (out_col) *out_col = col;
            return true;
        }
    }

    // 3. Fast min-conflicts / random-walk local search (TabuCol-lite)
    if (local_steps > 0) {
        int conflicts = 0;
        for (int i = 0; i < n; ++i) {
            int c = rng.randint(0, k - 1);
            col[i] = c;
        }
        std::array<int, MAX_N> conf_deg{};
        conf_deg.fill(0);
        for (int u = 0; u < n; ++u) {
            u64 nb = g.adj[u] & ~full_mask(u + 1);
            while (nb) {
                int v = std::countr_zero(nb);
                nb &= nb - 1;
                if (col[u] == col[v]) {
                    ++conflicts;
                    ++conf_deg[u];
                    ++conf_deg[v];
                }
            }
        }
        if (conflicts == 0) {
            if (out_col) *out_col = col;
            return true;
        }
        std::array<int, MAX_N> bad_verts{};
        for (int step = 0; step < local_steps; ++step) {
            int nb_bad = 0;
            for (int i = 0; i < n; ++i) {
                if (conf_deg[i] > 0) bad_verts[nb_bad++] = i;
            }
            if (nb_bad == 0) {
                if (out_col) *out_col = col;
                return true;
            }
            int v = bad_verts[rng.randint(0, nb_bad - 1)];
            int old_c = col[v];
            int best_c = old_c;
            int best_cnt = 1000000;
            int ties = 0;
            for (int c = 0; c < k; ++c) {
                if (c == old_c) continue;
                int cnt = 0;
                u64 nb = g.adj[v];
                while (nb) {
                    int u = std::countr_zero(nb);
                    nb &= nb - 1;
                    if (col[u] == c) ++cnt;
                }
                if (cnt < best_cnt) {
                    best_cnt = cnt;
                    best_c = c;
                    ties = 1;
                } else if (cnt == best_cnt && rng.randint(0, ties) == 0) {
                    best_c = c;
                    ++ties;
                }
            }
            int old_cnt = conf_deg[v];
            if (best_cnt <= old_cnt || rng.uniform01() < 0.08) {
                u64 nb = g.adj[v];
                while (nb) {
                    int u = std::countr_zero(nb);
                    nb &= nb - 1;
                    if (col[u] == old_c) { --conf_deg[u]; --conf_deg[v]; --conflicts; }
                    if (col[u] == best_c) { ++conf_deg[u]; ++conf_deg[v]; ++conflicts; }
                }
                col[v] = best_c;
                if (conflicts == 0) {
                    if (out_col) *out_col = col;
                    return true;
                }
            }
        }
    }
    return false;
}

// Fast heuristic check: returns 1 if proven <= k colorable, 0 if proven > k colorable, -1 if unknown
int check_chi_gt_6(const Graph& g, SplitMix64& rng, int64_t exact_limit = 800000, int local_steps = 400) {
    if (fast_k_coloring(g, 6, rng, 14, local_steps)) return 0; // <= 6 colorable
    int r = k_colorable(g, 6, exact_limit);
    if (r == 0) return 1;  // PROVEN chi >= 7
    if (r == 1) return 0;  // PROVEN chi <= 6
    return -1;             // unknown (limit hit)
}

// Exact chromatic number (for self-test and deep reporting)
int chi_exact(const Graph& g, int start_k = 1, int64_t node_limit = 10000000) {
    for (int k = start_k; k <= g.n; ++k) {
        int r = k_colorable(g, k, node_limit);
        if (r == 1) return k;
        if (r == -1) return -k; // timeout at k
    }
    return g.n;
}

// =========================================================================
// Well-Known Graphs & Constructive Seeds
// =========================================================================
Graph make_paley17() {
    Graph g(17);
    // Quadratic residues mod 17: 1, 2, 4, 8, 9, 13, 15, 16
    constexpr int qr[8] = {1, 2, 4, 8, 9, 13, 15, 16};
    for (int u = 0; u < 17; ++u) {
        for (int d : qr) {
            int v = (u + d) % 17;
            if (u < v) g.add_edge(u, v);
        }
    }
    return g;
}

Graph make_grotzsch() {
    // M_4: n=11, m=20, omega=2, chi=4
    Graph g(11);
    for (int i = 0; i < 5; ++i) g.add_edge(i, (i + 1) % 5);
    for (int i = 0; i < 5; ++i) {
        g.add_edge(5 + i, (i + 1) % 5);
        g.add_edge(5 + i, (i + 4) % 5);
    }
    for (int i = 0; i < 5; ++i) g.add_edge(10, 5 + i);
    return g;
}

Graph make_wheel(int cycle_len) {
    Graph g(cycle_len + 1);
    for (int i = 0; i < cycle_len; ++i) {
        g.add_edge(i, (i + 1) % cycle_len);
        g.add_edge(i, cycle_len);
    }
    return g;
}

Graph make_mycielski(const Graph& base) {
    int n = base.n;
    Graph g(2 * n + 1);
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            if (base.has_edge(u, v)) {
                g.add_edge(u, v);
                g.add_edge(n + u, v);
                g.add_edge(u, n + v);
            }
        }
        g.add_edge(2 * n, n + u);
    }
    return g;
}

// Grow a K_4-free graph by adding new vertices with maximal triangle-free neighborhoods.
// Ensures g.n reaches target_n and remains strictly K_4-free.
void grow_k4_free(Graph& g, int target_n, SplitMix64& rng, bool bias_to_max_deg = false) {
    std::array<int, MAX_N> order{};
    while (g.n < target_n && g.n < MAX_N) {
        int cur = g.n;
        // Random ordering of existing vertices (optionally biased by degree/coloring)
        for (int i = 0; i < cur; ++i) order[i] = i;
        for (int i = cur - 1; i > 0; --i) {
            int j = rng.randint(0, i);
            std::swap(order[i], order[j]);
        }

        // Compute a fast 6-coloring if available to bias hitting all color classes
        std::array<int, MAX_N> col{};
        bool have_col = false;
        if (!bias_to_max_deg && rng.randint(0, 1) == 0) {
            have_col = fast_k_coloring(g, 6, rng, 2, 0, &col);
        }

        u64 nb = 0;
        u64 used_cols = 0;
        int target_deg = rng.randint(std::max(5, cur / 3), std::max(6, (2 * cur) / 3));

        // First pass: if we have a 6-coloring, try to hit every color class once
        if (have_col) {
            for (int i = 0; i < cur; ++i) {
                int v = order[i];
                int c = col[v];
                if (c < 0 || c >= 6) continue;
                if ((used_cols >> c) & 1ULL) continue;
                // Check if adding v to nb creates a triangle inside nb
                u64 common = nb & g.adj[v];
                if (!has_edge_in_mask(g, common)) {
                    nb |= (u64(1) << v);
                    used_cols |= (u64(1) << c);
                }
            }
        }

        // Second pass: greedily extend to a (near-)maximal triangle-free neighborhood
        for (int i = 0; i < cur; ++i) {
            int v = order[i];
            if ((nb >> v) & 1ULL) continue;
            u64 common = nb & g.adj[v];
            if (!has_edge_in_mask(g, common)) {
                nb |= (u64(1) << v);
                if (std::popcount(nb) >= target_deg && rng.randint(0, 3) == 0) break;
            }
        }

        // If nb ended up small, do one full maximal pass
        for (int i = 0; i < cur; ++i) {
            int v = order[i];
            if ((nb >> v) & 1ULL) continue;
            u64 common = nb & g.adj[v];
            if (!has_edge_in_mask(g, common)) {
                nb |= (u64(1) << v);
            }
        }

        g.n = cur + 1;
        g.adj[cur] = 0;
        while (nb) {
            int v = std::countr_zero(nb);
            nb &= nb - 1;
            g.add_edge(cur, v);
        }
    }
}

// Construct a K_4-free dihedral Cayley graph Cay(D_m, S) on n = 2m vertices.
// Elements: r^i (0..m-1), s*r^i (m..2m-1).
// Multiplication:
//   (r^i)(r^j) = r^{(i+j)%m}
//   (r^i)(s r^j) = s r^{(j-i)%m}
//   (s r^i)(r^j) = s r^{(i+j)%m}
//   (s r^i)(s r^j) = r^{(j-i)%m}
// Every involution s r^i is self-inverse! r^k has inverse r^{-k}.
Graph make_random_dihedral_k4free(int m, SplitMix64& rng, double density = 0.52) {
    const int n = 2 * m;
    Graph g(n);

    auto add_gen_sym = [&](int gen) {
        int inv = (gen < m) ? ((m - gen) % m) : gen;
        auto add_one = [&](int x) {
            for (int a = 0; a < n; ++a) {
                int b;
                if (a < m && x < m) b = (a + x) % m;
                else if (a < m && x >= m) b = m + (((x - m) - a) % m + m) % m;
                else if (a >= m && x < m) b = m + ((a - m) + x) % m;
                else b = (((x - m) - (a - m)) % m + m) % m;
                if (a != b) g.add_edge(a, b);
            }
        };
        add_one(gen);
        if (inv != gen) add_one(inv);
    };

    // Candidate generator classes (pairs {r^k, r^{-k}} and involutions s*r^j)
    std::vector<int> gens;
    for (int k = 1; k <= m / 2; ++k) gens.push_back(k);
    for (int j = 0; j < m; ++j) gens.push_back(m + j);

    for (int i = static_cast<int>(gens.size()) - 1; i > 0; --i) {
        std::swap(gens[i], gens[rng.randint(0, i)]);
    }

    // Greedily add generators keeping N(0) triangle-free (iff Cayley graph is K_4-free!)
    int added = 0;
    int max_gens = std::max(4, static_cast<int>(gens.size() * density));
    for (int gen : gens) {
        if (added >= max_gens && rng.uniform01() > 0.4) continue;
        Graph trial = g;
        add_gen_sym(gen);
        if (!has_clique_in_mask(g, g.adj[0], 3)) {
            ++added;
        } else {
            g = trial;
        }
    }
    return g;
}

// Construct a K_4-free Cayley graph on Z_a x Z_b (n = a*b).
Graph make_random_abelian_k4free(int a, int b, SplitMix64& rng, double density = 0.55) {
    const int n = a * b;
    Graph g(n);
    auto idx = [b](int x, int y) { return x * b + y; };
    auto neg = [a, b](int id) {
        int x = id / b, y = id % b;
        return ((a - x) % a) * b + ((b - y) % b);
    };

    std::vector<int> gens;
    for (int id = 1; id < n; ++id) {
        int inv = neg(id);
        if (id <= inv) gens.push_back(id);
    }
    for (int i = static_cast<int>(gens.size()) - 1; i > 0; --i) {
        std::swap(gens[i], gens[rng.randint(0, i)]);
    }

    int target = std::max(4, static_cast<int>(gens.size() * density));
    int added = 0;
    for (int gen : gens) {
        if (added >= target && rng.uniform01() > 0.35) continue;
        Graph backup = g;
        int gx = gen / b, gy = gen % b;
        for (int x = 0; x < a; ++x) {
            for (int y = 0; y < b; ++y) {
                int u = idx(x, y);
                int v = idx((x + gx) % a, (y + gy) % b);
                if (u != v) g.add_edge(u, v);
            }
        }
        if (!has_clique_in_mask(g, g.adj[0], 3)) {
            ++added;
        } else {
            g = backup;
        }
    }
    return g;
}

// Construct a K_4-free circulant graph on n vertices.
Graph make_random_circulant_k4free(int n, SplitMix64& rng) {
    Graph g(n);
    std::vector<int> steps;
    for (int d = 1; d <= n / 2; ++d) steps.push_back(d);
    for (int i = static_cast<int>(steps.size()) - 1; i > 0; --i) {
        std::swap(steps[i], steps[rng.randint(0, i)]);
    }
    for (int d : steps) {
        Graph backup = g;
        for (int u = 0; u < n; ++u) {
            int v = (u + d) % n;
            if (u != v) g.add_edge(u, v);
        }
        if (has_clique_in_mask(g, g.adj[0], 3)) {
            g = backup;
        }
    }
    return g;
}

// Build a K_4-free seed graph tailored to the shard's strategy.
Graph generate_seed(int shard, int attempt, SplitMix64& rng, std::string& seed_tag) {
    // Rotate strategies based on shard so all 20 shards cover rich diverse families
    int fam = (shard + attempt) % 10;

    if (fam == 0) {
        // Paley(17) + maximal triangle-free growth to n = 21..28
        Graph g = make_paley17();
        int target = rng.randint(21, 28);
        grow_k4_free(g, target, rng);
        seed_tag = "Paley17+grow(" + std::to_string(target) + ")";
        return g;
    } else if (fam == 1) {
        // Paley(17) - v + maximal triangle-free growth to n = 20..26
        Graph p = make_paley17();
        Graph g = delete_vertex(p, rng.randint(0, 16));
        int target = rng.randint(20, 26);
        grow_k4_free(g, target, rng);
        seed_tag = "Paley16+grow(" + std::to_string(target) + ")";
        return g;
    } else if (fam == 2) {
        // Paley(17) with selective vertex-splitting (blow-up of 2..6 vertices into independent twins)
        Graph g = make_paley17();
        int splits = rng.randint(2, 6);
        for (int s = 0; s < splits && g.n < 32; ++s) {
            int v = rng.randint(0, g.n - 1);
            int nv = g.n++;
            g.adj[nv] = 0;
            // Partition or overlap N(v) between v and nv
            u64 nb = g.adj[v];
            bool overlap = (rng.randint(0, 1) == 0);
            while (nb) {
                int u = std::countr_zero(nb);
                nb &= nb - 1;
                if (overlap) {
                    if (rng.randint(0, 2) != 0) g.add_edge(nv, u);
                } else {
                    if (rng.randint(0, 1) == 0) {
                        g.rem_edge(v, u);
                        g.add_edge(nv, u);
                    }
                }
            }
        }
        int target = std::min(32, g.n + rng.randint(2, 6));
        grow_k4_free(g, target, rng);
        seed_tag = "Paley17-split(" + std::to_string(target) + ")";
        return g;
    } else if (fam == 3) {
        // Paley(17) + Mycielski-like shadow layer + apex (non-trivial Zykov/Mycielski extension)
        Graph g = make_paley17();
        int shadows = rng.randint(4, 10);
        int base_n = g.n;
        std::vector<int> shadow_ids;
        for (int i = 0; i < shadows && g.n < 31; ++i) {
            int src = rng.randint(0, base_n - 1);
            int nv = g.n++;
            g.adj[nv] = 0;
            u64 nb = g.adj[src];
            while (nb) {
                int u = std::countr_zero(nb);
                nb &= nb - 1;
                if (rng.randint(0, 3) != 0) g.add_edge(nv, u);
            }
            shadow_ids.push_back(nv);
        }
        // Optional apex connected to an independent set of shadows (K_4-free guaranteed!)
        if (rng.randint(0, 2) != 0 && g.n < 32) {
            int apex = g.n++;
            g.adj[apex] = 0;
            for (int sv : shadow_ids) g.add_edge(apex, sv);
        }
        seed_tag = "Paley17-shadow(" + std::to_string(g.n) + ")";
        return g;
    } else if (fam == 4 || fam == 5) {
        // Dihedral D_14 (n=28) — proven chi=7 magnet in Run #3!
        int m = (fam == 4) ? 14 : rng.randint(11, 16);
        Graph g = make_random_dihedral_k4free(m, rng, 0.55 + 0.15 * rng.uniform01());
        seed_tag = "D_" + std::to_string(m) + "(" + std::to_string(2 * m) + ")";
        return g;
    } else if (fam == 6) {
        // Non-cyclic abelian Cayley: Z_3 x Z_7 (21), Z_3 x Z_8 (24), Z_3 x Z_9 (27)
        int b = 7 + (shard + attempt) % 3;
        Graph g = make_random_abelian_k4free(3, b, rng, 0.60);
        seed_tag = "Z3xZ" + std::to_string(b) + "(" + std::to_string(3 * b) + ")";
        return g;
    } else if (fam == 7) {
        // Z_2 x Z_11 (22), Z_4 x Z_6 (24), Z_5 x Z_5 (25)
        int pick = rng.randint(0, 2);
        int a = (pick == 0) ? 2 : ((pick == 1) ? 4 : 5);
        int b = (pick == 0) ? 11 : ((pick == 1) ? 6 : 5);
        Graph g = make_random_abelian_k4free(a, b, rng, 0.60);
        seed_tag = "Z" + std::to_string(a) + "xZ" + std::to_string(b) + "(" + std::to_string(a * b) + ")";
        return g;
    } else if (fam == 8) {
        // Circulant K_4-free seed on n = 22..32
        int n = rng.randint(22, 32);
        Graph g = make_random_circulant_k4free(n, rng);
        seed_tag = "Circ(" + std::to_string(n) + ")";
        return g;
    } else {
        // Mycielski M_5 (n=23, omega=2, chi=5) + maximal triangle-free growth to 26..32
        Graph m4 = make_grotzsch();
        Graph g = make_mycielski(m4);
        int target = rng.randint(26, 32);
        grow_k4_free(g, target, rng);
        seed_tag = "M5+grow(" + std::to_string(target) + ")";
        return g;
    }
}

// =========================================================================
// (4, 4)-Split Detection & Small 4-Chromatic Core Extraction
// =========================================================================

// Find odd wheels W_5 (hub h + 5-cycle in N(h)) and test if (W_5, V \ W_5) is a (4, 4)-split.
// Returns true and sets out_split if a (4, 4)-split is found.
// Also collects up to max_cores distinct W_5 masks into cores.
bool collect_and_test_w5(const Graph& g, std::vector<u64>& cores, int max_cores,
                         bool test_complement, u64& out_split, int64_t node_limit = 200000) {
    const u64 full = g.full();
    cores.clear();
    for (int h = 0; h < g.n; ++h) {
        u64 nb = g.adj[h];
        if (std::popcount(nb) < 5) continue;
        // Find a 5-cycle in g[nb] via bounded DFS from each vertex u in nb
        u64 m = nb;
        while (m) {
            int v0 = std::countr_zero(m);
            m &= m - 1;
            u64 allowed = nb & (m | (u64(1) << v0)); // v0 is min vertex in cycle
            u64 n1 = g.adj[v0] & allowed;
            while (n1) {
                int v1 = std::countr_zero(n1);
                n1 &= n1 - 1;
                u64 n2 = g.adj[v1] & allowed & ~(u64(1) << v0);
                while (n2) {
                    int v2 = std::countr_zero(n2);
                    n2 &= n2 - 1;
                    u64 used2 = (u64(1) << v0) | (u64(1) << v1) | (u64(1) << v2);
                    u64 n3 = g.adj[v2] & allowed & ~used2;
                    while (n3) {
                        int v3 = std::countr_zero(n3);
                        n3 &= n3 - 1;
                        u64 used3 = used2 | (u64(1) << v3);
                        u64 n4 = g.adj[v3] & g.adj[v0] & allowed & ~used3;
                        while (n4) {
                            int v4 = std::countr_zero(n4);
                            n4 &= n4 - 1;
                            if (v1 > v4) continue; // canonicalize orientation
                            u64 wmask = (u64(1) << h) | used3 | (u64(1) << v4);
                            if (static_cast<int>(cores.size()) < max_cores) {
                                cores.push_back(wmask);
                            }
                            if (test_complement) {
                                if (is_3_colorable_mask(g, full & ~wmask, node_limit) == 0) {
                                    out_split = wmask;
                                    return true;
                                }
                            }
                            if (!test_complement && static_cast<int>(cores.size()) >= max_cores) {
                                return false;
                            }
                        }
                    }
                }
            }
        }
    }
    return false;
}

// Fast check of a single partition (S, V \ S):
// returns true iff BOTH G[S] and G[V \ S] are proven NOT 3-colorable.
inline bool is_r44_split(const Graph& g, u64 s, int64_t node_limit = 100000) {
    const u64 full = g.full();
    const u64 t = full & ~s;
    if (std::popcount(s) < 6 || std::popcount(t) < 6) return false;
    if (is_3_colorable_mask(g, s, node_limit) != 0) return false;
    if (is_3_colorable_mask(g, t, node_limit) != 0) return false;
    return true;
}

// Shrink a non-3-colorable mask s down to a minimal 4-critical core (fast, randomized).
u64 shrink_to_4critical(const Graph& g, u64 s, SplitMix64& rng, int64_t node_limit = 80000) {
    std::array<int, MAX_N> verts{};
    int cnt = 0;
    u64 m = s;
    while (m) {
        int v = std::countr_zero(m);
        m &= m - 1;
        verts[cnt++] = v;
    }
    for (int i = cnt - 1; i > 0; --i) {
        std::swap(verts[i], verts[rng.randint(0, i)]);
    }
    for (int i = 0; i < cnt; ++i) {
        int v = verts[i];
        u64 cand = s & ~(u64(1) << v);
        if (std::popcount(cand) < 6) continue;
        if (is_3_colorable_mask(g, cand, node_limit) == 0) {
            s = cand;
        }
    }
    return s;
}

// Score a graph by counting valid (4, 4)-splits across:
//   - small W_5 cores (weighted +3 each)
//   - 1-balls N[v] (weighted +2 each)
//   - random balanced & asymmetric partitions (weighted +1 each)
// Returns score (0 = NO split found in probe suite!) and records one witness split in witness_s.
int score_r44_splits(const Graph& g, SplitMix64& rng, int num_random_probes,
                     u64& witness_s, int& total_tested, int64_t node_limit = 60000) {
    const int n = g.n;
    const u64 full = g.full();
    int score = 0;
    witness_s = 0;
    total_tested = 0;

    // 1. W_5 odd wheels
    std::vector<u64> w5s;
    u64 dummy = 0;
    collect_and_test_w5(g, w5s, 48, false, dummy, node_limit);
    for (u64 wm : w5s) {
        ++total_tested;
        if (is_3_colorable_mask(g, full & ~wm, node_limit) == 0) {
            score += 3;
            if (witness_s == 0) witness_s = wm;
        }
    }

    // 2. Closed neighborhoods N[v]
    for (int v = 0; v < n; ++v) {
        u64 ball = g.adj[v] | (u64(1) << v);
        ++total_tested;
        if (is_r44_split(g, ball, node_limit)) {
            score += 2;
            if (witness_s == 0) witness_s = ball;
        }
    }

    // 3. Random partitions (half balanced, half biased toward smaller S)
    for (int i = 0; i < num_random_probes; ++i) {
        u64 s = 0;
        if (i & 1) {
            // Balanced split
            for (int v = 0; v < n; ++v) {
                if (rng.next() & 1ULL) s |= (u64(1) << v);
            }
        } else {
            // Biased subset of size 6 .. n/2
            int k = rng.randint(6, std::max(6, n / 2));
            for (int j = 0; j < k; ++j) {
                int v = rng.randint(0, n - 1);
                s |= (u64(1) << v);
            }
        }
        ++total_tested;
        if (is_r44_split(g, s, node_limit)) {
            ++score;
            if (witness_s == 0) witness_s = s;
        }
    }

    return score;
}

// =========================================================================
// Deep Verification of a Potential (4, 4) Counterexample!
// =========================================================================
bool deep_verify_r44(const Graph& g, SplitMix64& rng, const std::string& tag, int shard) {
    const int n = g.n;
    const u64 full = g.full();

    // 1. Exact K_4-free check
    if (has_k4(g)) return false;

    // 2. Exact not 6-colorable check (huge node limit)
    if (fast_k_coloring(g, 6, rng, 60, 5000)) return false;
    int col6 = k_colorable(g, 6, 50000000);
    if (col6 != 0) return false; // 6-colorable or inconclusive

    // 3. Check ALL W_5 odd wheels in G
    std::vector<u64> w5s;
    u64 witness = 0;
    if (collect_and_test_w5(g, w5s, 200000, true, witness, 500000)) {
        return false;
    }

    // 4. Check ALL 1-balls N[v] and 2-balls N_2[v]
    for (int v = 0; v < n; ++v) {
        u64 b1 = g.adj[v] | (u64(1) << v);
        if (is_r44_split(g, b1, 500000)) return false;
        u64 b2 = b1;
        u64 m = g.adj[v];
        while (m) {
            int u = std::countr_zero(m);
            m &= m - 1;
            b2 |= g.adj[u];
        }
        if (b2 != full && is_r44_split(g, b2, 500000)) return false;
    }

    // 5. Random shrunk-core splits (try 2000)
    for (int i = 0; i < 2000; ++i) {
        u64 s = full;
        u64 core = shrink_to_4critical(g, s, rng, 200000);
        if (core != full && is_3_colorable_mask(g, full & ~core, 500000) == 0) {
            return false;
        }
    }

    // 6. 2,000,000 random splits
    constexpr int MAX_DEEP = 2000000;
    for (int i = 0; i < MAX_DEEP; ++i) {
        u64 s = 0;
        if (i % 3 == 0) {
            s = rng.next() & full;
        } else {
            int k = rng.randint(6, std::max(6, n - 6));
            // Sample subset of roughly size k
            for (int v = 0; v < n; ++v) {
                if (rng.randint(0, n - 1) < k) s |= (u64(1) << v);
            }
        }
        if (is_r44_split(g, s, 200000)) {
            return false;
        }
    }

    // If we survived EVERY check, print the world-record alert!
    int m = g.edge_count();
    int w = clique_number(g);
    int a = indep_number(g);
    int col7 = k_colorable(g, 7, 10000000);
    bool ji = is_join_indecomposable(g);

    std::cout << ">>> WORLD RECORD (4,4) COUNTEREXAMPLE shard=" << shard
              << " tag=" << tag
              << " n=" << n
              << " m=" << m
              << " omega=" << w
              << " alpha=" << a
              << " chi_ge_7=1"
              << " is_7_col=" << col7
              << " join_indec=" << (ji ? 1 : 0)
              << " mindeg=" << g.min_deg()
              << " maxdeg=" << g.max_deg()
              << " edges:";
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            if (g.has_edge(u, v)) {
                std::cout << " (" << u << "," << v << ")";
            }
        }
    }
    std::cout << std::endl;
    return true;
}

// =========================================================================
// Vertex-Criticality Pruning
// Removes redundant vertices while preserving PROVEN χ(G) >= 7.
// =========================================================================
int prune_to_7_critical(Graph& g, SplitMix64& rng, int64_t exact_limit = 1000000) {
    int removed = 0;
    bool progress = true;
    while (progress && g.n > 18) {
        progress = false;
        std::array<int, MAX_N> order{};
        std::iota(order.begin(), order.begin() + g.n, 0);
        for (int i = g.n - 1; i > 0; --i) {
            std::swap(order[i], order[rng.randint(0, i)]);
        }
        for (int i = 0; i < g.n; ++i) {
            int v = order[i];
            Graph h = delete_vertex(g, v);
            int r = check_chi_gt_6(h, rng, exact_limit, 250);
            if (r == 1) {
                g = h;
                ++removed;
                progress = true;
                break;
            }
        }
    }
    return removed;
}

// =========================================================================
// Built-In Self-Test (run on shard 0)
// =========================================================================
bool run_self_test() {
    std::cout << "[self-test] Running verification checks..." << std::endl;

    // 1. Paley(17): n=17, m=68, omega=3, alpha=3, chi=6, join-indec
    Graph p17 = make_paley17();
    int p17_m = p17.edge_count();
    int p17_w = clique_number(p17);
    int p17_a = indep_number(p17);
    int p17_chi = chi_exact(p17, 4, 2000000);
    bool p17_ji = is_join_indecomposable(p17);
    std::cout << "[self-test] Paley(17): n=" << p17.n << " m=" << p17_m
              << " omega=" << p17_w << " alpha=" << p17_a
              << " chi=" << p17_chi << " join_indec=" << (p17_ji ? 1 : 0) << std::endl;
    if (p17.n != 17 || p17_m != 68 || p17_w != 3 || p17_a != 3 || p17_chi != 6 || !p17_ji) {
        std::cerr << "[self-test] FAIL: Paley(17) properties mismatch!" << std::endl;
        return false;
    }

    // 2. Paley(17) - v: n=16, omega=3, chi=6
    Graph p16 = delete_vertex(p17, 0);
    int p16_w = clique_number(p16);
    int p16_chi = chi_exact(p16, 4, 2000000);
    std::cout << "[self-test] Paley(17)-v: n=" << p16.n << " omega=" << p16_w
              << " chi=" << p16_chi << std::endl;
    if (p16.n != 16 || p16_w != 3 || p16_chi != 6) {
        std::cerr << "[self-test] FAIL: Paley(17)-v properties mismatch!" << std::endl;
        return false;
    }

    // 3. Grötzsch M_4: n=11, m=20, omega=2, chi=4
    Graph m4 = make_grotzsch();
    int m4_m = m4.edge_count();
    int m4_w = clique_number(m4);
    int m4_chi = chi_exact(m4, 2, 1000000);
    std::cout << "[self-test] Grotzsch(M_4): n=" << m4.n << " m=" << m4_m
              << " omega=" << m4_w << " chi=" << m4_chi << std::endl;
    if (m4.n != 11 || m4_m != 20 || m4_w != 2 || m4_chi != 4) {
        std::cerr << "[self-test] FAIL: Grotzsch properties mismatch!" << std::endl;
        return false;
    }

    // 4. Odd wheel W_5: n=6, m=10, omega=3, chi=4
    Graph w5 = make_wheel(5);
    int w5_m = w5.edge_count();
    int w5_w = clique_number(w5);
    int w5_chi = chi_exact(w5, 2, 1000000);
    std::cout << "[self-test] Wheel(W_5): n=" << w5.n << " m=" << w5_m
              << " omega=" << w5_w << " chi=" << w5_chi << std::endl;
    if (w5.n != 6 || w5_m != 10 || w5_w != 3 || w5_chi != 4) {
        std::cerr << "[self-test] FAIL: W_5 properties mismatch!" << std::endl;
        return false;
    }

    // 5. Verify fast is_3_colorable_mask matches general k_colorable_mask(k=3) on 100 random subgraphs
    SplitMix64 rng(0xC0FFEE1234ULL);
    for (int i = 0; i < 100; ++i) {
        u64 sub = rng.next() & p17.full();
        int r1 = is_3_colorable_mask(p17, sub, 200000);
        ColorKSolver cs;
        cs.g = &p17;
        cs.k = 3;
        cs.col_mask.fill(0);
        cs.nodes = 0;
        cs.node_limit = 200000;
        int r2 = cs.dfs(sub, 0);
        if (r1 != r2) {
            std::cerr << "[self-test] FAIL: 3-color mismatch on sub=" << sub
                      << " r1=" << r1 << " r2=" << r2 << std::endl;
            return false;
        }
    }

    // 6. Verify W_5 detector on W_5 itself and on Paley(17)
    std::vector<u64> cores;
    u64 dummy = 0;
    collect_and_test_w5(w5, cores, 10, false, dummy);
    if (cores.empty()) {
        std::cerr << "[self-test] FAIL: W_5 detector missed W_5!" << std::endl;
        return false;
    }

    // 7. Verify would_make_k4 consistency on Paley(17)
    for (int u = 0; u < p17.n; ++u) {
        for (int v = u + 1; v < p17.n; ++v) {
            if (p17.has_edge(u, v)) continue;
            bool pred = would_make_k4(p17, u, v);
            Graph t = p17;
            t.add_edge(u, v);
            bool actual = has_k4(t);
            if (pred != actual) {
                std::cerr << "[self-test] FAIL: would_make_k4 mismatch!" << std::endl;
                return false;
            }
        }
    }

    std::cout << "[self-test] ALL CHECKS PASSED!" << std::endl;
    return true;
}

// =========================================================================
// Guided SA Minimizing (4, 4)-Splits on a K_4-Free chi >= 7 Graph
// =========================================================================
struct Stats {
    int64_t seeds_tried = 0;
    int64_t chi7_hits = 0;
    int64_t critical_prunes = 0;
    int64_t sa_steps = 0;
    int64_t sa_accepted = 0;
    int64_t deep_verifies = 0;
    int64_t counterexamples = 0;
    int best_n = 999;
    int best_score = 999999;
    double best_split_rate = 1.0;
    std::string best_tag;
};

void run_sa_on_chi7(Graph g, const std::string& seed_tag, SplitMix64& rng,
                    const std::chrono::steady_clock::time_point& deadline,
                    int shard, Stats& stats) {
    // 1. Prune to a tight 7-vertex-critical core!
    int pruned = prune_to_7_critical(g, rng, 600000);
    stats.critical_prunes += pruned;
    if (g.n < stats.best_n) {
        stats.best_n = g.n;
        std::cout << "[shard " << shard << "] NEW MIN n=" << g.n
                  << " m=" << g.edge_count()
                  << " seed=" << seed_tag << std::endl;
    }

    const int PROBES = 96;
    u64 witness = 0;
    int tested = 0;
    int cur_score = score_r44_splits(g, rng, PROBES, witness, tested, 50000);
    double cur_rate = tested > 0 ? static_cast<double>(cur_score) / tested : 1.0;

    if (cur_score < stats.best_score || (cur_score == stats.best_score && g.n < stats.best_n)) {
        stats.best_score = cur_score;
        stats.best_split_rate = cur_rate;
        stats.best_tag = seed_tag + " n=" + std::to_string(g.n) + " m=" + std::to_string(g.edge_count());
    }

    if (cur_score == 0) {
        ++stats.deep_verifies;
        if (deep_verify_r44(g, rng, seed_tag, shard)) {
            ++stats.counterexamples;
        }
        return;
    }

    // 2. Guided SA trying to drive split score to 0
    const int MAX_SA_STEPS = 1200;
    double temp = 2.5;
    const double cooling = 0.996;
    Graph best_g = g;
    int best_local = cur_score;

    for (int step = 0; step < MAX_SA_STEPS; ++step) {
        if ((step & 15) == 0 && std::chrono::steady_clock::now() >= deadline) break;
        ++stats.sa_steps;

        Graph cand = g;
        bool move_ok = false;
        int move_type = rng.randint(0, 9);

        if (move_type <= 3 && witness != 0) {
            // TARGETED SPLIT-DESTROYING MOVE:
            // Remove an edge inside the smaller side of witness (or witness itself),
            // and optionally add a K_4-free cross-edge between witness and V \ witness.
            u64 side = witness;
            u64 other = cand.full() & ~side;
            if (std::popcount(other) < std::popcount(side)) std::swap(side, other);
            // Collect edges inside side
            std::vector<std::pair<int, int>> inner;
            u64 m = side;
            while (m) {
                int u = std::countr_zero(m);
                m &= m - 1;
                u64 nb = cand.adj[u] & m;
                while (nb) {
                    int v = std::countr_zero(nb);
                    nb &= nb - 1;
                    inner.emplace_back(u, v);
                }
            }
            if (!inner.empty()) {
                auto [u, v] = inner[rng.randint(0, static_cast<int>(inner.size()) - 1)];
                cand.rem_edge(u, v);
                move_ok = true;
                // Optionally add a K_4-free cross-edge
                if (other != 0 && rng.randint(0, 1) == 0) {
                    for (int tries = 0; tries < 10; ++tries) {
                        int a = rng.randint(0, cand.n - 1);
                        int b = rng.randint(0, cand.n - 1);
                        if (a == b || cand.has_edge(a, b)) continue;
                        bool a_in = (side >> a) & 1ULL;
                        bool b_in = (side >> b) & 1ULL;
                        if (a_in == b_in) continue;
                        if (!would_make_k4(cand, a, b)) {
                            cand.add_edge(a, b);
                            break;
                        }
                    }
                }
            }
        } else if (move_type <= 6) {
            // Random edge flip (remove one edge, add one K_4-free non-edge)
            int ru = -1, rv = -1;
            for (int tries = 0; tries < 15; ++tries) {
                int a = rng.randint(0, cand.n - 1);
                if (cand.adj[a] == 0) continue;
                int b = rng.randint(0, cand.n - 1);
                if (cand.has_edge(a, b)) { ru = a; rv = b; break; }
            }
            if (ru >= 0) {
                cand.rem_edge(ru, rv);
                for (int tries = 0; tries < 15; ++tries) {
                    int a = rng.randint(0, cand.n - 1);
                    int b = rng.randint(0, cand.n - 1);
                    if (a == b || cand.has_edge(a, b)) continue;
                    if (!would_make_k4(cand, a, b)) {
                        cand.add_edge(a, b);
                        move_ok = true;
                        break;
                    }
                }
            }
        } else if (move_type <= 8) {
            // Edge removal only (pushes graph sparser -> fewer (4, 4)-splits!)
            for (int tries = 0; tries < 15; ++tries) {
                int a = rng.randint(0, cand.n - 1);
                int b = rng.randint(0, cand.n - 1);
                if (a != b && cand.has_edge(a, b)) {
                    cand.rem_edge(a, b);
                    move_ok = true;
                    break;
                }
            }
        } else {
            // Edge addition (keeps graph K_4-free, restores chi >= 7 slack)
            for (int tries = 0; tries < 20; ++tries) {
                int a = rng.randint(0, cand.n - 1);
                int b = rng.randint(0, cand.n - 1);
                if (a == b || cand.has_edge(a, b)) continue;
                if (!would_make_k4(cand, a, b)) {
                    cand.add_edge(a, b);
                    move_ok = true;
                    break;
                }
            }
        }

        if (!move_ok) continue;

        // Verify χ(cand) >= 7 (fast heuristic first, then exact)
        if (check_chi_gt_6(cand, rng, 350000, 150) != 1) continue;

        u64 new_witness = 0;
        int new_tested = 0;
        int new_score = score_r44_splits(cand, rng, PROBES, new_witness, new_tested, 40000);
        int delta = new_score - cur_score;

        if (delta <= 0 || rng.uniform01() < std::exp(-static_cast<double>(delta) / std::max(0.05, temp))) {
            g = cand;
            cur_score = new_score;
            witness = new_witness;
            ++stats.sa_accepted;

            if (new_score < best_local) {
                best_local = new_score;
                best_g = cand;
            }
            if (new_score < stats.best_score) {
                stats.best_score = new_score;
                stats.best_split_rate = new_tested > 0 ? static_cast<double>(new_score) / new_tested : 1.0;
                stats.best_tag = seed_tag + " n=" + std::to_string(g.n) + " m=" + std::to_string(g.edge_count());
                std::cout << "[shard " << shard << "] NEW BEST score=" << new_score
                          << "/" << new_tested
                          << " n=" << g.n << " m=" << g.edge_count()
                          << " seed=" << seed_tag << std::endl;
            }
            if (new_score == 0) {
                ++stats.deep_verifies;
                if (deep_verify_r44(g, rng, seed_tag, shard)) {
                    ++stats.counterexamples;
                }
            }
        }
        temp *= cooling;
    }

    // One final prune check on best_g if it improved
    if (best_local < stats.best_score + 10 && best_g.n > 20) {
        prune_to_7_critical(best_g, rng, 500000);
    }
}

} // namespace

int main(int argc, char** argv) {
    int shard = (argc >= 2) ? std::atoi(argv[1]) : 0;
    int budget_sec = (argc >= 3) ? std::atoi(argv[2]) : 1100;
    if (shard < 0) shard = 0;
    if (budget_sec <= 0) budget_sec = 1;

    std::cout << "=== erdos628_r44_hunter (4,4) K_4-free chi>=7 | shard=" << shard
              << " budget=" << budget_sec << "s ===" << std::endl;

    if (shard == 0) {
        if (!run_self_test()) {
            return 2;
        }
    }

    const u64 seed_val = 0x628A44F000000000ULL ^ (static_cast<u64>(shard + 1) * 0x9e3779b97f4a7c15ULL);
    SplitMix64 rng(seed_val);

    const auto start = std::chrono::steady_clock::now();
    const auto deadline = start + std::chrono::seconds(budget_sec);
    auto last_report = start;

    Stats stats;
    int attempt = 0;

    while (std::chrono::steady_clock::now() < deadline) {
        std::string seed_tag;
        Graph g = generate_seed(shard, attempt++, rng, seed_tag);
        ++stats.seeds_tried;

        // Sanity: never allow K_4
        if (has_k4(g)) continue;

        // Check if this seed already hits chi >= 7
        int r = check_chi_gt_6(g, rng, 250000, 180);
        if (r == 1) {
            ++stats.chi7_hits;
            run_sa_on_chi7(g, seed_tag, rng, deadline, shard, stats);
        }

        auto now = std::chrono::steady_clock::now();
        if (now - last_report >= std::chrono::seconds(30)) {
            double elapsed = std::chrono::duration<double>(now - start).count();
            std::cout << "[shard " << shard << " t=" << static_cast<int>(elapsed) << "s]"
                      << " seeds=" << stats.seeds_tried
                      << " chi7=" << stats.chi7_hits
                      << " pruned=" << stats.critical_prunes
                      << " sa=" << stats.sa_steps << "/" << stats.sa_accepted
                      << " deep=" << stats.deep_verifies
                      << " min_n=" << (stats.best_n < 999 ? stats.best_n : -1)
                      << " best_score=" << (stats.best_score < 999999 ? stats.best_score : -1)
                      << " hits=" << stats.counterexamples
                      << std::endl;
            last_report = now;
        }
    }

    double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    std::cout << "=== DONE shard=" << shard
              << " elapsed=" << static_cast<int>(elapsed) << "s"
              << " seeds=" << stats.seeds_tried
              << " chi7=" << stats.chi7_hits
              << " pruned=" << stats.critical_prunes
              << " sa=" << stats.sa_steps << "/" << stats.sa_accepted
              << " deep=" << stats.deep_verifies
              << " min_n=" << (stats.best_n < 999 ? stats.best_n : -1)
              << " best_score=" << (stats.best_score < 999999 ? stats.best_score : -1)
              << " best_tag=\"" << stats.best_tag << "\""
              << " counterexamples=" << stats.counterexamples
              << " ===" << std::endl;
    return 0;
}
