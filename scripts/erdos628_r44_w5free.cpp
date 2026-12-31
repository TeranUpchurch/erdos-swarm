// erdos628_r44_w5free.cpp — Compact K_4-Free + W_5-Free (and Locally-Bipartite Bonus Tier)
// 7-Chromatic (4, 4) Counterexample Hunter for Erdős Problem #628.
//
// Insight:
//   Dense K_4-free χ=7 graphs like D_14(28) and Circ(31) are saturated with 6-vertex W_5
//   odd wheels, giving ~240 (4,4)-splits. Requiring W_5-free (no C_5 in any N(v)) — or the
//   bonus tier of LOCALLY BIPARTITE (no odd cycle C_{2r+1} in any N(v), killing ALL odd
//   wheels W_{2r+1} AND K_4 simultaneously!) — forces every 4-chromatic core to be larger,
//   squeezing V \ S below χ = 4!
//
// For ANY Cayley graph Cay(Γ, S):
//   - K_4-free          <=> G[S] is triangle-free
//   - W_5-free          <=> G[S] has no 5-cycle
//   - locally bipartite <=> G[S] is bipartite (2-colorable) — O(1) check on N(0)!
//
// Families screened (n = 28..56, all fit in uint64_t):
//   - Dihedral D_m (m = 14..28, n = 28..56)
//   - Abelian Z_a × Z_b (n = 28..56)
//   - Non-abelian S_4 × Z_2 (n = 48) and A_4 × Z_3 (n = 36)
//   - Circulants Circ(n) (n = 28..56)
//   - SG(10, 3) (n = 50, ω = 3, W_5-free, χ = 6) + 1..6 vertices with W_5-free growth
//
// CLI: ./erdos628_r44_w5free <shard> [budget_sec]
// Compile:
//   g++ -O3 -std=c++20 -march=native -Wall -Wextra -Wshadow erdos628_r44_w5free.cpp -o erdos628_r44_w5free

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

// =========================================================================
// Structural Checks: Clique, Triangle, C_5, W_5, Bipartite / Locally-Bipartite
// =========================================================================
inline bool has_edge_in_mask(const Graph& g, u64 m) {
    while (m) {
        int v = std::countr_zero(m);
        m &= m - 1;
        if (g.adj[v] & m) return true;
    }
    return false;
}

bool has_triangle_in_mask(const Graph& g, u64 cand) {
    if (std::popcount(cand) < 3) return false;
    u64 m = cand;
    while (m) {
        int v = std::countr_zero(m);
        m &= m - 1;
        u64 nb = g.adj[v] & m;
        if (std::popcount(nb) >= 2 && has_edge_in_mask(g, nb)) return true;
    }
    return false;
}

bool has_clique_in_mask(const Graph& g, u64 cand, int need) {
    if (need <= 0) return true;
    int cnt = std::popcount(cand);
    if (cnt < need) return false;
    if (need == 1) return true;
    if (need == 2) return has_edge_in_mask(g, cand);
    if (need == 3) return has_triangle_in_mask(g, cand);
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

int clique_number(const Graph& g) {
    for (int k = std::min(g.n, 6); k >= 1; --k) {
        if (has_clique_in_mask(g, g.full(), k)) return k;
    }
    return 0;
}

// Fast exact check: does g[mask] contain a 5-cycle (not necessarily induced)?
bool has_c5_in_mask(const Graph& g, u64 mask) {
    if (std::popcount(mask) < 5) return false;
    u64 m = mask;
    while (m) {
        int v0 = std::countr_zero(m);
        m &= m - 1;
        u64 allowed = m; // all vertices strictly > v0 in mask
        u64 n1 = g.adj[v0] & allowed;
        while (n1) {
            int v1 = std::countr_zero(n1);
            n1 &= n1 - 1;
            u64 n2 = g.adj[v1] & allowed & ~(u64(1) << v1);
            while (n2) {
                int v2 = std::countr_zero(n2);
                n2 &= n2 - 1;
                u64 used2 = (u64(1) << v1) | (u64(1) << v2);
                u64 n3 = g.adj[v2] & allowed & ~used2;
                while (n3) {
                    int v3 = std::countr_zero(n3);
                    n3 &= n3 - 1;
                    u64 used3 = used2 | (u64(1) << v3);
                    u64 n4 = g.adj[v3] & g.adj[v0] & allowed & ~used3;
                    if (n4) return true;
                }
            }
        }
    }
    return false;
}

// Check if g[mask] is bipartite (2-colorable).
bool is_bipartite_mask(const Graph& g, u64 mask) {
    u64 unvis = mask;
    u64 col0 = 0, col1 = 0;
    std::array<int, MAX_N> q{};
    while (unvis) {
        int start = std::countr_zero(unvis);
        u64 sbit = u64(1) << start;
        unvis &= ~sbit;
        col0 |= sbit;
        int head = 0, tail = 0;
        q[tail++] = start;
        while (head < tail) {
            int u = q[head++];
            bool u0 = (col0 >> u) & u64(1);
            u64 nb = g.adj[u] & mask;
            if (u0) {
                if (nb & col0) return false;
                u64 nxt = nb & unvis;
                while (nxt) {
                    int v = std::countr_zero(nxt);
                    u64 vb = u64(1) << v;
                    nxt &= ~vb;
                    unvis &= ~vb;
                    col1 |= vb;
                    q[tail++] = v;
                }
            } else {
                if (nb & col1) return false;
                u64 nxt = nb & unvis;
                while (nxt) {
                    int v = std::countr_zero(nxt);
                    u64 vb = u64(1) << v;
                    nxt &= ~vb;
                    unvis &= ~vb;
                    col0 |= vb;
                    q[tail++] = v;
                }
            }
        }
    }
    return true;
}

bool is_w5_free(const Graph& g) {
    for (int h = 0; h < g.n; ++h) {
        if (has_c5_in_mask(g, g.adj[h])) return false;
    }
    return true;
}

bool is_locally_bipartite(const Graph& g) {
    for (int h = 0; h < g.n; ++h) {
        if (!is_bipartite_mask(g, g.adj[h])) return false;
    }
    return true;
}

// Check if g is vertex-transitive Cayley: N(0) checks suffice!
bool has_w5_at_vertex(const Graph& g, int h) {
    return has_c5_in_mask(g, g.adj[h]);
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
// Fast Exact 3-Colorability & General k-Colorability
// =========================================================================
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

struct Color3Solver {
    const Graph* g = nullptr;
    int64_t nodes = 0;
    int64_t node_limit = 500000;

    int dfs(u64 uncolored, u64 c0, u64 c1, u64 c2) {
        if (++nodes > node_limit) return -1;
        while (uncolored != 0) {
            bool propagated = false;
            u64 tmp = uncolored;
            int best_v = -1, best_avail = 4, best_deg = -1, best_ok = 0;
            while (tmp) {
                int v = std::countr_zero(tmp);
                tmp &= tmp - 1;
                const u64 nb = g->adj[v];
                int ok = 0, avail = 0;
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
                    best_avail = avail; best_deg = d; best_v = v; best_ok = ok;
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

int is_3_colorable_mask(const Graph& g, u64 subset, int64_t node_limit = 200000) {
    u64 rem = peel_deg_le_k(g, subset, 2);
    int cnt = std::popcount(rem);
    if (cnt <= 3) return 1;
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
                c0 = u64(1) << a; c1 = u64(1) << b; c2 = u64(1) << c;
                rem &= ~(c0 | c1 | c2);
                found_tri = true;
            }
        }
    }
    if (!found_tri) {
        int a = std::countr_zero(rem);
        if (a >= g.n) return 1;
        u64 nb = g.adj[a] & rem;
        c0 = u64(1) << a;
        rem &= ~c0;
        if (nb) {
            int b = std::countr_zero(nb);
            c1 = u64(1) << b;
            rem &= ~c1;
        }
    }
    Color3Solver solver{&g, 0, node_limit};
    return solver.dfs(rem, c0, c1, c2);
}

struct ColorKSolver {
    const Graph* g = nullptr;
    int k = 6;
    std::array<u64, 12> col_mask{};
    int64_t nodes = 0;
    int64_t node_limit = 1000000;

    int dfs(u64 uncolored, int used_cols) {
        if (uncolored == 0) return 1;
        if (++nodes > node_limit) return -1;
        int best_v = -1, best_avail = k + 1, best_deg = -1;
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
                if ((nb & col_mask[c]) == 0) { ok |= (1u << c); ++avail; }
            }
            if (used_cols < k) { ok |= (1u << used_cols); ++avail; }
            if (avail == 0) return 0;
            int d = std::popcount(nb & uncolored);
            if (avail < best_avail || (avail == best_avail && d > best_deg)) {
                best_avail = avail; best_deg = d; best_v = v; best_ok = ok;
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
            int r = dfs(next_u, (c == used_cols) ? (used_cols + 1) : used_cols);
            col_mask[c] &= ~bit;
            if (r == 1) return 1;
            if (r == -1) unknown = true;
        }
        return unknown ? -1 : 0;
    }
};

int k_colorable(const Graph& g, int k, int64_t node_limit = 1000000) {
    u64 rem = peel_deg_le_k(g, g.full(), k - 1);
    if (std::popcount(rem) <= k) return 1;
    if (k == 3) return is_3_colorable_mask(g, rem, node_limit);

    ColorKSolver solver;
    solver.g = &g;
    solver.k = k;
    solver.col_mask.fill(0);
    solver.nodes = 0;
    solver.node_limit = node_limit;

    int used = 0;
    if (k >= 3) {
        int ba = -1, bb = -1, bc = -1, best_sc = -1;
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
                        int sc = da + db + std::popcount(g.adj[c] & rem);
                        if (sc > best_sc) { best_sc = sc; ba = a; bb = b; bc = c; }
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
        int a = std::countr_zero(rem);
        solver.col_mask[0] = u64(1) << a;
        rem &= ~solver.col_mask[0];
        used = 1;
    }
    return solver.dfs(rem, used);
}

// Fast heuristic k-coloring (DSATUR + random greedy + TabuCol-lite min-conflicts).
bool fast_k_coloring(const Graph& g, int k, SplitMix64& rng,
                     int greedy_tries = 12, int local_steps = 600,
                     std::array<int, MAX_N>* out_col = nullptr) {
    const int n = g.n;
    if (n <= k) {
        if (out_col) { for (int i = 0; i < n; ++i) (*out_col)[i] = i; }
        return true;
    }
    std::array<int, MAX_N> col{};
    std::array<u64, 12> cmask{};

    // 1. DSATUR greedy
    {
        u64 uncol = g.full();
        cmask.fill(0);
        bool ok = true;
        while (uncol) {
            int best_v = -1, best_sat = -1, best_deg = -1;
            u64 m = uncol;
            while (m) {
                int v = std::countr_zero(m);
                m &= m - 1;
                int sat = 0;
                for (int c = 0; c < k; ++c) if (g.adj[v] & cmask[c]) ++sat;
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
        if (ok) { if (out_col) *out_col = col; return true; }
    }

    // 2. Random-order greedy
    std::array<int, MAX_N> perm{};
    std::iota(perm.begin(), perm.begin() + n, 0);
    for (int t = 0; t < greedy_tries; ++t) {
        for (int i = n - 1; i > 0; --i) std::swap(perm[i], perm[rng.randint(0, i)]);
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
        if (ok) { if (out_col) *out_col = col; return true; }
    }

    // 3. Min-conflicts / random walk
    if (local_steps > 0) {
        for (int i = 0; i < n; ++i) col[i] = rng.randint(0, k - 1);
        std::array<int, MAX_N> conf_deg{};
        conf_deg.fill(0);
        int conflicts = 0;
        for (int u = 0; u < n; ++u) {
            u64 nb = g.adj[u] & ~full_mask(u + 1);
            while (nb) {
                int v = std::countr_zero(nb);
                nb &= nb - 1;
                if (col[u] == col[v]) { ++conflicts; ++conf_deg[u]; ++conf_deg[v]; }
            }
        }
        if (conflicts == 0) { if (out_col) *out_col = col; return true; }
        std::array<int, MAX_N> bad{};
        for (int step = 0; step < local_steps; ++step) {
            int nb_bad = 0;
            for (int i = 0; i < n; ++i) if (conf_deg[i] > 0) bad[nb_bad++] = i;
            if (nb_bad == 0) { if (out_col) *out_col = col; return true; }
            int v = bad[rng.randint(0, nb_bad - 1)];
            int old_c = col[v], best_c = old_c, best_cnt = 1000000, ties = 0;
            for (int c = 0; c < k; ++c) {
                if (c == old_c) continue;
                int cnt = 0;
                u64 nb = g.adj[v];
                while (nb) {
                    int u = std::countr_zero(nb);
                    nb &= nb - 1;
                    if (col[u] == c) ++cnt;
                }
                if (cnt < best_cnt) { best_cnt = cnt; best_c = c; ties = 1; }
                else if (cnt == best_cnt && rng.randint(0, ties) == 0) { best_c = c; ++ties; }
            }
            if (best_cnt <= conf_deg[v] || rng.uniform01() < 0.08) {
                u64 nb = g.adj[v];
                while (nb) {
                    int u = std::countr_zero(nb);
                    nb &= nb - 1;
                    if (col[u] == old_c) { --conf_deg[u]; --conf_deg[v]; --conflicts; }
                    if (col[u] == best_c) { ++conf_deg[u]; ++conf_deg[v]; ++conflicts; }
                }
                col[v] = best_c;
                if (conflicts == 0) { if (out_col) *out_col = col; return true; }
            }
        }
    }
    return false;
}

// =========================================================================
// Generic Finite Group Table for Cayley Graphs (up to n = 64)
// =========================================================================
struct Group {
    std::string name;
    int n = 0;
    std::vector<int> mul;  // mul[a*n + b]
    std::vector<int> inv;  // inv[a]
    std::vector<std::pair<int, int>> gen_classes; // {x, inv(x)} (or {x, -1} if involution)

    inline int op(int a, int b) const { return mul[a * n + b]; }

    void build_classes() {
        gen_classes.clear();
        std::vector<bool> seen(n, false);
        for (int x = 1; x < n; ++x) {
            if (seen[x]) continue;
            int ix = inv[x];
            seen[x] = true;
            if (ix == x) {
                gen_classes.emplace_back(x, -1);
            } else {
                seen[ix] = true;
                gen_classes.emplace_back(x, ix);
            }
        }
    }

    void add_class(Graph& g, int cls_idx) const {
        auto [x, ix] = gen_classes[cls_idx];
        for (int a = 0; a < n; ++a) {
            int b = op(a, x);
            if (a != b) g.add_edge(a, b);
            if (ix >= 0) {
                int c = op(a, ix);
                if (a != c) g.add_edge(a, c);
            }
        }
    }
};

Group make_cyclic(int n) {
    Group G;
    G.name = "Circ(" + std::to_string(n) + ")";
    G.n = n;
    G.mul.resize(n * n);
    G.inv.resize(n);
    for (int a = 0; a < n; ++a) {
        G.inv[a] = (n - a) % n;
        for (int b = 0; b < n; ++b) G.mul[a * n + b] = (a + b) % n;
    }
    G.build_classes();
    return G;
}

Group make_dihedral(int m) {
    Group G;
    int n = 2 * m;
    G.name = "D_" + std::to_string(m) + "(" + std::to_string(n) + ")";
    G.n = n;
    G.mul.resize(n * n);
    G.inv.resize(n);
    for (int a = 0; a < n; ++a) {
        for (int b = 0; b < n; ++b) {
            int r;
            if (a < m && b < m) r = (a + b) % m;
            else if (a < m && b >= m) r = m + (((b - m) - a) % m + m) % m;
            else if (a >= m && b < m) r = m + ((a - m) + b) % m;
            else r = (((b - m) - (a - m)) % m + m) % m;
            G.mul[a * n + b] = r;
            if (r == 0) G.inv[a] = b;
        }
    }
    G.build_classes();
    return G;
}

Group make_abelian_2(int a, int b) {
    Group G;
    int n = a * b;
    G.name = "Z" + std::to_string(a) + "xZ" + std::to_string(b) + "(" + std::to_string(n) + ")";
    G.n = n;
    G.mul.resize(n * n);
    G.inv.resize(n);
    for (int u = 0; u < n; ++u) {
        int ux = u / b, uy = u % b;
        G.inv[u] = ((a - ux) % a) * b + ((b - uy) % b);
        for (int v = 0; v < n; ++v) {
            int vx = v / b, vy = v % b;
            G.mul[u * n + v] = ((ux + vx) % a) * b + ((uy + vy) % b);
        }
    }
    G.build_classes();
    return G;
}

// Build S_4 x Z_2 (n = 48) or A_4 x Z_3 (n = 36)
Group make_perm_product(bool use_s4, int z_ord) {
    using Perm = std::array<int, 4>;
    std::vector<Perm> perms;
    Perm p{0, 1, 2, 3};
    do {
        if (!use_s4) {
            // Even permutation check
            int invs = 0;
            for (int i = 0; i < 4; ++i)
                for (int j = i + 1; j < 4; ++j)
                    if (p[i] > p[j]) ++invs;
            if (invs % 2 != 0) continue;
        }
        perms.push_back(p);
    } while (std::next_permutation(p.begin(), p.end()));

    const int np = static_cast<int>(perms.size());
    auto find_p = [&](const Perm& q) {
        for (int i = 0; i < np; ++i) if (perms[i] == q) return i;
        return -1;
    };

    Group G;
    int n = np * z_ord;
    G.name = (use_s4 ? "S4xZ" : "A4xZ") + std::to_string(z_ord) + "(" + std::to_string(n) + ")";
    G.n = n;
    G.mul.resize(n * n);
    G.inv.resize(n);
    for (int a = 0; a < n; ++a) {
        int ap = a / z_ord, az = a % z_ord;
        for (int b = 0; b < n; ++b) {
            int bp = b / z_ord, bz = b % z_ord;
            Perm c{};
            for (int i = 0; i < 4; ++i) c[i] = perms[ap][perms[bp][i]];
            int r = find_p(c) * z_ord + ((az + bz) % z_ord);
            G.mul[a * n + b] = r;
            if (r == 0) G.inv[a] = b;
        }
    }
    G.build_classes();
    return G;
}

bool verify_group(const Group& G) {
    if (G.n <= 0 || G.n > MAX_N) return false;
    for (int a = 0; a < G.n; ++a) {
        if (G.op(0, a) != a || G.op(a, 0) != a) return false;
        if (G.op(a, G.inv[a]) != 0 || G.op(G.inv[a], a) != 0) return false;
    }
    return true;
}

// Build a random Cayley graph on G enforcing either:
//   mode_local_bip = true:  G[S] is BIPARTITE (implies K_4-free AND W_{2r+1}-free for ALL r!)
//   mode_local_bip = false: G[S] is triangle-free AND C_5-free (implies K_4-free AND W_5-free!)
Graph build_cayley_w5free(const Group& G, SplitMix64& rng, bool mode_local_bip, double target_frac) {
    Graph g(G.n);
    std::vector<int> order(G.gen_classes.size());
    std::iota(order.begin(), order.end(), 0);
    for (int i = static_cast<int>(order.size()) - 1; i > 0; --i) {
        std::swap(order[i], order[rng.randint(0, i)]);
    }

    int target = std::max(3, static_cast<int>(order.size() * target_frac));
    int added = 0;
    for (int cls : order) {
        if (added >= target && rng.uniform01() > 0.35) continue;
        Graph backup = g;
        G.add_class(g, cls);
        bool ok = false;
        if (mode_local_bip) {
            ok = is_bipartite_mask(g, g.adj[0]);
        } else {
            ok = !has_triangle_in_mask(g, g.adj[0]) && !has_c5_in_mask(g, g.adj[0]);
        }
        if (ok) ++added;
        else g = backup;
    }
    return g;
}

// =========================================================================
// Schrijver Graphs SG(n, k)
// =========================================================================
Graph make_schrijver(int sn, int sk) {
    std::vector<int> masks;
    std::vector<int> comb(sk);
    auto gen = [&](auto&& self, int start, int idx) -> void {
        if (idx == sk) {
            bool ok = true;
            for (int i = 0; i < sk; ++i) {
                int diff = (comb[(i + 1) % sk] - comb[i] + sn) % sn;
                if (diff == 1) { ok = false; break; }
            }
            if (ok) {
                int m = 0;
                for (int x : comb) m |= (1 << x);
                masks.push_back(m);
            }
            return;
        }
        for (int x = start; x <= sn - (sk - idx); ++x) {
            comb[idx] = x;
            self(self, x + 1, idx + 1);
        }
    };
    gen(gen, 0, 0);

    Graph g(static_cast<int>(masks.size()));
    for (int i = 0; i < g.n; ++i) {
        for (int j = i + 1; j < g.n; ++j) {
            if ((masks[i] & masks[j]) == 0) g.add_edge(i, j);
        }
    }
    return g;
}

// Extend SG(10, 3) (n=50, omega=3, W_5-free, chi=6) by 1..6 vertices while staying K_4-free & W_5-free.
Graph extend_sg10_3_w5free(const Graph& sg10, int add_verts, SplitMix64& rng) {
    Graph g = sg10;
    std::array<int, MAX_N> order{};
    for (int step = 0; step < add_verts && g.n < 56; ++step) {
        int cur = g.n;
        std::iota(order.begin(), order.begin() + cur, 0);
        for (int i = cur - 1; i > 0; --i) std::swap(order[i], order[rng.randint(0, i)]);

        // Optionally bias to hit all 6 color classes of a fast 6-coloring
        std::array<int, MAX_N> col{};
        bool have_col = fast_k_coloring(g, 6, rng, 2, 0, &col);
        u64 used_cols = 0;

        int nv = g.n++;
        g.adj[nv] = 0;
        int added_deg = 0;
        int target_deg = rng.randint(10, 22);

        auto try_add_nb = [&](int u) -> bool {
            if (g.has_edge(nv, u)) return false;
            g.add_edge(nv, u);
            // Must not create triangle in N(nv) (guarantees no K_4)
            if (has_edge_in_mask(g, g.adj[nv] & g.adj[u])) {
                g.rem_edge(nv, u);
                return false;
            }
            // Must not create C_5 in N(nv) or N(u) (guarantees no W_5!)
            if (has_w5_at_vertex(g, nv) || has_w5_at_vertex(g, u)) {
                g.rem_edge(nv, u);
                return false;
            }
            return true;
        };

        if (have_col) {
            for (int i = 0; i < cur; ++i) {
                int u = order[i];
                int c = col[u];
                if (c < 0 || c >= 6 || ((used_cols >> c) & 1ULL)) continue;
                if (try_add_nb(u)) {
                    used_cols |= (u64(1) << c);
                    ++added_deg;
                }
            }
        }
        for (int i = 0; i < cur && added_deg < target_deg; ++i) {
            int u = order[i];
            if (try_add_nb(u)) ++added_deg;
        }
    }
    return g;
}

// =========================================================================
// (4, 4)-Split Probe (optimized for W_5-free graphs!)
// =========================================================================
inline bool is_r44_split(const Graph& g, u64 s, int64_t node_limit = 100000) {
    u64 t = g.full() & ~s;
    if (std::popcount(s) < 7 || std::popcount(t) < 7) return false;
    if (is_3_colorable_mask(g, s, node_limit) != 0) return false;
    if (is_3_colorable_mask(g, t, node_limit) != 0) return false;
    return true;
}

int probe_r44_splits(const Graph& g, SplitMix64& rng, int num_probes, int64_t node_limit = 80000) {
    int hits = 0;
    const int n = g.n;
    const u64 full = g.full();

    // 1. 1-balls N[v] (for small sample)
    for (int v = 0; v < std::min(n, 8); ++v) {
        u64 b1 = g.adj[v] | (u64(1) << v);
        if (is_r44_split(g, b1, node_limit)) ++hits;
    }

    // 2. Random balanced & asymmetric splits
    for (int i = 0; i < num_probes; ++i) {
        u64 s = 0;
        if (i & 1) {
            s = rng.next() & full;
        } else {
            int k = rng.randint(8, std::max(8, n / 2));
            for (int v = 0; v < n; ++v) {
                if (rng.randint(0, n - 1) < k) s |= (u64(1) << v);
            }
        }
        if (is_r44_split(g, s, node_limit)) ++hits;
    }
    return hits;
}

void print_graph_alert(const char* tag, const Graph& g, const std::string& gname,
                       bool loc_bip, bool proven_chi7, int split_hits, int probes, int shard) {
    std::cout << ">>> " << tag
              << " shard=" << shard
              << " group=" << gname
              << " n=" << g.n
              << " m=" << g.edge_count()
              << " mindeg=" << g.min_deg()
              << " maxdeg=" << g.max_deg()
              << " omega=" << clique_number(g)
              << " w5_free=" << (is_w5_free(g) ? 1 : 0)
              << " loc_bip=" << (loc_bip ? 1 : 0)
              << " proven_chi7=" << (proven_chi7 ? 1 : 0)
              << " splits=" << split_hits << "/" << probes
              << " join_indec=" << (is_join_indecomposable(g) ? 1 : 0)
              << " edges:";
    for (int u = 0; u < g.n; ++u) {
        for (int v = u + 1; v < g.n; ++v) {
            if (g.has_edge(u, v)) std::cout << " (" << u << "," << v << ")";
        }
    }
    std::cout << std::endl;
}

// =========================================================================
// Self-Test (shard 0)
// =========================================================================
bool run_self_test() {
    std::cout << "[self-test] Running W_5-free & locally-bipartite verification..." << std::endl;

    // 1. SG(9, 3): n=30, m=138, omega=3, W_5-free=true, locally bipartite=true
    Graph sg9 = make_schrijver(9, 3);
    int sg9_m = sg9.edge_count();
    int sg9_w = clique_number(sg9);
    bool sg9_w5 = is_w5_free(sg9);
    bool sg9_lb = is_locally_bipartite(sg9);
    std::cout << "[self-test] SG(9,3): n=" << sg9.n << " m=" << sg9_m
              << " omega=" << sg9_w << " w5_free=" << (sg9_w5 ? 1 : 0)
              << " loc_bip=" << (sg9_lb ? 1 : 0) << std::endl;
    if (sg9.n != 30 || sg9_m != 138 || sg9_w != 3 || !sg9_w5 || !sg9_lb) {
        std::cerr << "[self-test] FAIL: SG(9,3) mismatch!" << std::endl;
        return false;
    }

    // 2. SG(10, 3): n=50, m=425, omega=3, W_5-free=true, locally bipartite=false
    Graph sg10 = make_schrijver(10, 3);
    int sg10_m = sg10.edge_count();
    bool sg10_w5 = is_w5_free(sg10);
    bool sg10_lb = is_locally_bipartite(sg10);
    std::cout << "[self-test] SG(10,3): n=" << sg10.n << " m=" << sg10_m
              << " w5_free=" << (sg10_w5 ? 1 : 0)
              << " loc_bip=" << (sg10_lb ? 1 : 0) << std::endl;
    if (sg10.n != 50 || sg10_m != 425 || !sg10_w5 || sg10_lb) {
        std::cerr << "[self-test] FAIL: SG(10,3) mismatch!" << std::endl;
        return false;
    }

    // 3. Non-abelian groups S_4 x Z_2 (48) and A_4 x Z_3 (36)
    Group s4z2 = make_perm_product(true, 2);
    Group a4z3 = make_perm_product(false, 3);
    if (!verify_group(s4z2) || s4z2.n != 48 || !verify_group(a4z3) || a4z3.n != 36) {
        std::cerr << "[self-test] FAIL: S4xZ2 or A4xZ3 group invalid!" << std::endl;
        return false;
    }
    std::cout << "[self-test] Groups verified: " << s4z2.name << " (" << s4z2.gen_classes.size()
              << " gen classes), " << a4z3.name << " (" << a4z3.gen_classes.size()
              << " gen classes)" << std::endl;

    // 4. Verify Cayley locally-bipartite construction on D_14
    SplitMix64 rng(0xB19A11ULL);
    Group d14 = make_dihedral(14);
    Graph g = build_cayley_w5free(d14, rng, true, 0.8);
    if (has_k4(g) || !is_w5_free(g) || !is_locally_bipartite(g)) {
        std::cerr << "[self-test] FAIL: D_14 loc_bip graph violated invariant!" << std::endl;
        return false;
    }
    std::cout << "[self-test] Sample D_14 loc_bip: n=" << g.n << " m=" << g.edge_count()
              << " deg=" << g.deg(0) << " (all invariants verified)" << std::endl;

    std::cout << "[self-test] ALL CHECKS PASSED!" << std::endl;
    return true;
}

} // namespace

int main(int argc, char** argv) {
    int shard = (argc >= 2) ? std::atoi(argv[1]) : 0;
    int budget_sec = (argc >= 3) ? std::atoi(argv[2]) : 1100;
    if (shard < 0) shard = 0;
    if (budget_sec <= 0) budget_sec = 1;

    std::cout << "=== erdos628_r44_w5free (4,4) K_4-free + W_5-free | shard=" << shard
              << " budget=" << budget_sec << "s ===" << std::endl;

    if (shard == 0) {
        if (!run_self_test()) return 2;
    }

    // Build group menu (all n in 28..56)
    std::vector<Group> groups;
    for (int m = 14; m <= 28; ++m) groups.push_back(make_dihedral(m));
    groups.push_back(make_perm_product(true, 2));   // S_4 x Z_2 (48)
    groups.push_back(make_perm_product(false, 3));  // A_4 x Z_3 (36)
    const std::pair<int, int> abels[] = {
        {2, 14}, {2, 15}, {2, 16}, {4, 8}, {2, 18}, {3, 12}, {6, 6}, {4, 9},
        {4, 10}, {5, 8}, {2, 21}, {4, 11}, {3, 15}, {2, 23}, {4, 12}, {6, 8},
        {7, 7}, {5, 10}, {3, 17}, {4, 13}, {6, 9}, {5, 11}, {7, 8}
    };
    for (auto [a, b] : abels) groups.push_back(make_abelian_2(a, b));
    for (int n = 28; n <= 56; n += 2) groups.push_back(make_cyclic(n));

    // Precompute SG(10, 3) once
    Graph sg10 = make_schrijver(10, 3);

    const u64 seed_val = 0x5F44000000000000ULL ^ 0x628E99A1B2C3D4E5ULL ^
                         (static_cast<u64>(shard + 1) * 0x9e3779b97f4a7c15ULL);
    SplitMix64 rng(seed_val);

    const auto start = std::chrono::steady_clock::now();
    const auto deadline = start + std::chrono::seconds(budget_sec);
    auto last_report = start;

    int64_t tested = 0;
    int64_t loc_bip_tested = 0;
    int64_t hard_6col = 0;
    int64_t proven_chi7 = 0;
    int64_t proven_chi7_loc_bip = 0;
    int64_t zero_split_hits = 0;
    int best_deg = 0;
    std::string best_deg_tag;
    int best_splits = 999999;
    int best_n_chi7 = 999;

    int iter = 0;
    while (std::chrono::steady_clock::now() < deadline) {
        Graph g;
        std::string gname;
        bool loc_bip = false;

        // Rotate across: W_5-free Cayley, LOCALLY-BIPARTITE Cayley (bonus tier), and SG(10,3)+growth
        int pick = (shard + iter++) % 12;
        if (pick == 11) {
            int add_v = rng.randint(1, 6);
            g = extend_sg10_3_w5free(sg10, add_v, rng);
            gname = "SG(10,3)+" + std::to_string(add_v);
            loc_bip = false;
        } else {
            const Group& G = groups[(shard * 7 + iter + rng.randint(0, 5)) % groups.size()];
            loc_bip = (pick % 3 == 0); // ~1/3 strictly locally bipartite bonus tier!
            double frac = 0.65 + 0.35 * rng.uniform01();
            g = build_cayley_w5free(G, rng, loc_bip, frac);
            gname = G.name + (loc_bip ? "[LOCBIP]" : "[W5FREE]");
        }

        ++tested;
        if (loc_bip) ++loc_bip_tested;

        int d0 = g.min_deg();
        if (d0 > best_deg) {
            best_deg = d0;
            best_deg_tag = gname + " n=" + std::to_string(g.n) + " m=" + std::to_string(g.edge_count());
        }

        // Fast 6-coloring filter: reject immediately if 6-colorable
        if (fast_k_coloring(g, 6, rng, 10, 450)) continue;

        // Passed fast 6-coloring! Run stronger local search before calling exact solver
        if (fast_k_coloring(g, 6, rng, 20, 2000)) continue;

        // Now try exact 6-coloring check
        int64_t ex_lim = (g.n <= 36) ? 1500000 : 400000;
        int col6 = k_colorable(g, 6, ex_lim);
        if (col6 == 1) continue; // 6-colorable

        bool is_proven = (col6 == 0);
        if (is_proven) {
            ++proven_chi7;
            if (loc_bip) ++proven_chi7_loc_bip;
        } else {
            ++hard_6col;
        }

        // Probe for (4, 4)-splits!
        int probes = is_proven ? 256 : 96;
        int splits = probe_r44_splits(g, rng, probes, is_proven ? 120000 : 40000);
        bool improved_splits = (splits < best_splits);
        bool improved_n = (is_proven && g.n < best_n_chi7);
        if (improved_splits) best_splits = splits;
        if (improved_n) best_n_chi7 = g.n;

        if (is_proven) {
            if (splits == 0) {
                // Double-check with 2000 more probes before alerting WORLD RECORD!
                int deep_splits = probe_r44_splits(g, rng, 2000, 200000);
                if (deep_splits == 0) {
                    ++zero_split_hits;
                    print_graph_alert("WORLD RECORD (4,4) W5-FREE CANDIDATE", g, gname,
                                      loc_bip, true, 0, probes + 2000, shard);
                } else {
                    std::cout << "[shard " << shard << "] NEAR_MISS " << gname
                              << " n=" << g.n << " m=" << g.edge_count()
                              << " splits=" << deep_splits << "/2000" << std::endl;
                }
            } else if (improved_splits || improved_n) {
                print_graph_alert("PROVEN_CHI7_W5FREE", g, gname,
                                  loc_bip, true, splits, probes, shard);
            }
        } else if (hard_6col <= 3 || splits == 0) {
            print_graph_alert("HARD_6COL_W5FREE", g, gname,
                              loc_bip, false, splits, probes, shard);
        }

        auto now = std::chrono::steady_clock::now();
        if (now - last_report >= std::chrono::seconds(30)) {
            double elapsed = std::chrono::duration<double>(now - start).count();
            std::cout << "[shard " << shard << " t=" << static_cast<int>(elapsed) << "s]"
                      << " tested=" << tested
                      << " locbip=" << loc_bip_tested
                      << " hard6=" << hard_6col
                      << " proven7=" << proven_chi7
                      << " proven7_lb=" << proven_chi7_loc_bip
                      << " zero_splits=" << zero_split_hits
                      << " best_mindeg=" << best_deg
                      << " best_splits=" << (best_splits < 999999 ? best_splits : -1)
                      << std::endl;
            last_report = now;
        }
    }

    double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    std::cout << "=== DONE shard=" << shard
              << " elapsed=" << static_cast<int>(elapsed) << "s"
              << " tested=" << tested
              << " locbip=" << loc_bip_tested
              << " hard6=" << hard_6col
              << " proven7=" << proven_chi7
              << " proven7_locbip=" << proven_chi7_loc_bip
              << " zero_splits=" << zero_split_hits
              << " best_mindeg=" << best_deg
              << " best_deg_tag=\"" << best_deg_tag << "\""
              << " best_splits=" << (best_splits < 999999 ? best_splits : -1)
              << " ===" << std::endl;
    return 0;
}
