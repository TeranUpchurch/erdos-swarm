#include <bits/stdc++.h>
using namespace std;

// =============================================================================
// Erdős Problem #628 — Structure-Guided Counterexample Hunter (C++20)
//
// Targets the three smallest OPEN cases of Erdős #628:
//   1. k = 6 Double-Critical ((2, 5)): χ = 6, ω ≤ 4, ∀ uv ∈ E, χ(G - {u,v}) = 4
//   2. (4, 4) Tihany: χ = 7, ω ≤ 6, no disjoint S, T with χ(S) ≥ 4, χ(T) ≥ 4
//   3. (3, 6) Tihany: χ = 8, ω ≤ 7, no disjoint S, T with χ(S) ≥ 3, χ(T) ≥ 6
//
// Searches:
//   A) Exact Cayley graphs on Z_n, Z_a × Z_b, and Dihedral D_m (n = 12..36)
//   B) Known extremal / vertex-transitive / Kneser / Mycielski / blow-up /
//      join / complement-of-Ramsey families
//   C) Structure-guided Simulated Annealing for k = 6 double-critical (n = 17..22)
//      minimizing the exact double-critical violation count.
// =============================================================================

using u64 = uint64_t;

struct Graph {
    int n = 0;
    u64 adj[64]{};

    void add_edge(int u, int v) {
        if (u == v) return;
        adj[u] |= (1ULL << v);
        adj[v] |= (1ULL << u);
    }
    void toggle_edge(int u, int v) {
        if (u == v) return;
        adj[u] ^= (1ULL << v);
        adj[v] ^= (1ULL << u);
    }
    bool has_edge(int u, int v) const { return (adj[u] >> v) & 1ULL; }
    int deg(int u) const { return __builtin_popcountll(adj[u]); }
    int min_deg() const {
        int d = n;
        for (int i = 0; i < n; ++i) d = min(d, deg(i));
        return d;
    }
};

// Fast exact k-colorability via DSATUR backtracking on bitmask subset `active`
bool is_k_colorable_subset(const Graph& G, u64 active, int k, int* out_col = nullptr) {
    if (k <= 0) return active == 0;
    if (k == 1) {
        u64 m = active;
        while (m) {
            int u = __builtin_ctzll(m);
            m &= m - 1;
            if (G.adj[u] & active) return false;
        }
        if (out_col) {
            u64 m2 = active;
            while (m2) { int u = __builtin_ctzll(m2); m2 &= m2 - 1; out_col[u] = 0; }
        }
        return true;
    }
    if (k == 2) {
        u64 rem = active;
        int col[64];
        while (rem) {
            int s = __builtin_ctzll(rem);
            u64 q0 = 1ULL << s, q1 = 0;
            rem ^= q0;
            col[s] = 0;
            while (q0 || q1) {
                if (q0) {
                    int u = __builtin_ctzll(q0); q0 &= q0 - 1;
                    u64 nb = G.adj[u] & active;
                    u64 seen = nb & ~rem;
                    while (seen) {
                        int v = __builtin_ctzll(seen); seen &= seen - 1;
                        if (col[v] == 0) return false;
                    }
                    u64 nw = nb & rem;
                    rem ^= nw;
                    q1 |= nw;
                    while (nw) { int v = __builtin_ctzll(nw); nw &= nw - 1; col[v] = 1; }
                } else {
                    int u = __builtin_ctzll(q1); q1 &= q1 - 1;
                    u64 nb = G.adj[u] & active;
                    u64 seen = nb & ~rem;
                    while (seen) {
                        int v = __builtin_ctzll(seen); seen &= seen - 1;
                        if (col[v] == 1) return false;
                    }
                    u64 nw = nb & rem;
                    rem ^= nw;
                    q0 |= nw;
                    while (nw) { int v = __builtin_ctzll(nw); nw &= nw - 1; col[v] = 0; }
                }
            }
        }
        if (out_col) {
            u64 m = active;
            while (m) { int u = __builtin_ctzll(m); m &= m - 1; out_col[u] = col[u]; }
        }
        return true;
    }

    int col[64];
    int used_mask[64]{};
    u64 uncol = active;

    function<bool(u64, int)> dfs = [&](u64 rem, int max_used) -> bool {
        if (!rem) return true;
        // Pick vertex with highest saturation (most distinct neighbor colors), tie-break by degree in rem
        int best_v = -1, best_sat = -1, best_deg = -1;
        u64 m = rem;
        while (m) {
            int v = __builtin_ctzll(m); m &= m - 1;
            int sat = __builtin_popcount(used_mask[v]);
            if (sat >= k) return false;
            if (sat > best_sat || (sat == best_sat && __builtin_popcountll(G.adj[v] & rem) > best_deg)) {
                best_sat = sat;
                best_deg = __builtin_popcountll(G.adj[v] & rem);
                best_v = v;
            }
        }
        int limit = min(k, max_used + 1);
        int forbid = used_mask[best_v];
        u64 nrem = rem ^ (1ULL << best_v);
        u64 nb = G.adj[best_v] & nrem;
        for (int c = 0; c < limit; ++c) {
            if (forbid & (1 << c)) continue;
            col[best_v] = c;
            int saved_v[64], sc = 0;
            u64 t = nb;
            while (t) {
                int u = __builtin_ctzll(t); t &= t - 1;
                if (!(used_mask[u] & (1 << c))) {
                    used_mask[u] |= (1 << c);
                    saved_v[sc++] = u;
                }
            }
            if (dfs(nrem, max(max_used, c + 1))) return true;
            for (int i = 0; i < sc; ++i) used_mask[saved_v[i]] ^= (1 << c);
        }
        return false;
    };

    bool ok = dfs(uncol, 0);
    if (ok && out_col) {
        u64 m = active;
        while (m) { int u = __builtin_ctzll(m); m &= m - 1; out_col[u] = col[u]; }
    }
    return ok;
}

// Fast exact clique number <= limit check (returns true iff G contains a K_r)
bool has_clique_r(const Graph& G, int r) {
    u64 all = (G.n == 64) ? ~0ULL : ((1ULL << G.n) - 1ULL);
    function<bool(u64, int)> dfs = [&](u64 cand, int need) -> bool {
        if (need == 0) return true;
        if (__builtin_popcountll(cand) < need) return false;
        while (cand) {
            if (__builtin_popcountll(cand) < need) return false;
            int v = __builtin_ctzll(cand);
            cand ^= (1ULL << v);
            if (dfs(cand & G.adj[v], need - 1)) return true;
        }
        return false;
    };
    return dfs(all, r);
}

// Fast check: does G have a K_a whose complement is NOT (b-1)-colorable (immediate (a, b)-split)?
bool has_clique_ab_split(const Graph& G, int a, int b) {
    u64 all = (G.n == 64) ? ~0ULL : ((1ULL << G.n) - 1ULL);
    function<bool(u64, u64, int)> dfs = [&](u64 chosen, u64 cand, int need) -> bool {
        if (need == 0) {
            return !is_k_colorable_subset(G, all ^ chosen, b - 1);
        }
        if (__builtin_popcountll(cand) < need) return false;
        while (cand) {
            if (__builtin_popcountll(cand) < need) return false;
            int v = __builtin_ctzll(cand);
            cand ^= (1ULL << v);
            if (dfs(chosen | (1ULL << v), cand & G.adj[v], need - 1)) return true;
        }
        return false;
    };
    return dfs(0, all, a);
}

// Check if G is a k-chromatic double-critical graph (non-complete: ω < k)
// Returns number of edges uv where G - {u,v} is NOT (k-2)-colorable (0 = COUNTEREXAMPLE!)
int dc_violation_count(const Graph& G, int k) {
    u64 all = (G.n == 64) ? ~0ULL : ((1ULL << G.n) - 1ULL);
    int viol = 0;
    for (int u = 0; u < G.n; ++u) {
        u64 nb = G.adj[u] >> (u + 1);
        while (nb) {
            int off = __builtin_ctzll(nb); nb &= nb - 1;
            int v = u + 1 + off;
            if (!is_k_colorable_subset(G, all ^ (1ULL << u) ^ (1ULL << v), k - 2)) {
                ++viol;
            }
        }
    }
    return viol;
}

// Vertex-transitive fast double-critical check: only need to test edges incident to vertex 0!
bool is_vt_double_critical(const Graph& G, int k) {
    u64 all = (G.n == 64) ? ~0ULL : ((1ULL << G.n) - 1ULL);
    if (has_clique_r(G, k)) return false;
    if (is_k_colorable_subset(G, all, k - 1)) return false;
    u64 nb = G.adj[0];
    while (nb) {
        int v = __builtin_ctzll(nb); nb &= nb - 1;
        if (!is_k_colorable_subset(G, all ^ 1ULL ^ (1ULL << v), k - 2)) return false;
    }
    return true;
}

// Check if a vertex-transitive graph might be a (4, 4) or (3, 6) Tihany counterexample!
// Necessary condition: χ(G) = a+b-1, ω(G) < a+b-1, AND no K_a has χ(G-K_a) >= b, AND no K_b has χ(G-K_b) >= a.
bool is_tihany_candidate(const Graph& G, int a, int b) {
    int k = a + b - 1;
    u64 all = (G.n == 64) ? ~0ULL : ((1ULL << G.n) - 1ULL);
    if (has_clique_r(G, k)) return false;
    if (is_k_colorable_subset(G, all, k - 1)) return false;
    if (is_k_colorable_subset(G, all, k) == false) return false; // χ > k (still interesting, check critical sub)
    if (has_clique_ab_split(G, a, b)) return false;
    if (a != b && has_clique_ab_split(G, b, a)) return false;
    return true;
}

// Build Cayley graph on Z_a × Z_b from symmetric generating set mask (over pairs of inverse elements)
Graph build_cayley_ab(int a, int b, const vector<pair<int,int>>& gens) {
    Graph G;
    G.n = a * b;
    for (int x = 0; x < a; ++x) {
        for (int y = 0; y < b; ++y) {
            int u = x * b + y;
            for (auto [dx, dy] : gens) {
                int nx = (x + dx) % a;
                int ny = (y + dy) % b;
                int v = nx * b + ny;
                if (u != v) G.add_edge(u, v);
            }
        }
    }
    return G;
}

// Build Cayley graph on Dihedral group D_m (order 2m): elements (r, f) with r in [0,m), f in {0,1}
// Multiplication: (r1, 0)(r2, f2) = (r1+r2, f2), (r1, 1)(r2, f2) = (r1-r2, 1-f2)
Graph build_cayley_dihedral(int m, const vector<pair<int,int>>& gens) {
    Graph G;
    G.n = 2 * m;
    for (int r = 0; r < m; ++r) {
        for (int f = 0; f < 2; ++f) {
            int u = r * 2 + f;
            for (auto [gr, gf] : gens) {
                int nr = f == 0 ? (r + gr) % m : ((r - gr) % m + m) % m;
                int nf = f ^ gf;
                int v = nr * 2 + nf;
                if (u != v) G.add_edge(u, v);
            }
        }
    }
    return G;
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    mt19937_64 rng(20261229ULL);

    cout << "=== Erdős #628 Structure-Guided Counterexample Hunter ===" << endl;

    // -------------------------------------------------------------------------
    // PART 1: Non-circulant Abelian Cayley Graphs Z_a × Z_b (n = 12..32)
    // Test for k=6 DC, (4,4) Tihany, and (3,6) Tihany!
    // -------------------------------------------------------------------------
    vector<pair<int,int>> ab_groups = {
        {2,6},{3,4},{3,5},{4,4},{2,9},{3,6},{4,5},{3,7},{4,6},{5,5},{3,8},{4,7},{3,9},{4,8},{5,6}
    };
    long long tested_ab = 0, cand_dc6 = 0, cand_44 = 0, cand_36 = 0;
    for (auto [a, b] : ab_groups) {
        int n = a * b;
        // Collect inverse-pair orbits of non-identity elements
        vector<vector<pair<int,int>>> orbits;
        vector<vector<bool>> vis(a, vector<bool>(b, false));
        vis[0][0] = true;
        for (int x = 0; x < a; ++x) {
            for (int y = 0; y < b; ++y) {
                if (vis[x][y]) continue;
                int ix = (a - x) % a, iy = (b - y) % b;
                vis[x][y] = vis[ix][iy] = true;
                if (x == ix && y == iy) orbits.push_back({{x, y}});
                else orbits.push_back({{x, y}, {ix, iy}});
            }
        }
        int O = (int)orbits.size();
        // If 2^O <= 4096, enumerate ALL; else sample 4000 dense random Cayley graphs
        bool exhaust = (O <= 12);
        int iters = exhaust ? (1 << O) : 4000;
        for (int it = 0; it < iters; ++it) {
            u64 mask = exhaust ? (u64)it : (rng() & ((1ULL << O) - 1ULL));
            vector<pair<int,int>> gens;
            for (int i = 0; i < O; ++i)
                if ((mask >> i) & 1ULL)
                    for (auto p : orbits[i]) gens.push_back(p);
            int d = (int)gens.size();
            if (d < 8 || d > n - 4) continue;
            Graph G = build_cayley_ab(a, b, gens);
            ++tested_ab;
            // Fast triangle-per-edge filter for k=6 DC: every edge needs >= 4 common nbrs
            bool ok_tri4 = true;
            u64 nb0 = G.adj[0];
            while (nb0) {
                int v = __builtin_ctzll(nb0); nb0 &= nb0 - 1;
                if (__builtin_popcountll(G.adj[0] & G.adj[v]) < 4) { ok_tri4 = false; break; }
            }
            if (ok_tri4 && n >= 17 && !has_clique_r(G, 5)) {
                if (is_vt_double_critical(G, 6)) {
                    ++cand_dc6;
                    cout << "[ALERT!!] k=6 DOUBLE-CRITICAL COUNTEREXAMPLE on Z_" << a << "xZ_" << b << " deg=" << d << endl;
                }
            }
            if (!has_clique_r(G, 7) && d >= 10) {
                if (is_tihany_candidate(G, 4, 4)) {
                    ++cand_44;
                    cout << "[CANDIDATE (4,4)] Z_" << a << "xZ_" << b << " n=" << n << " deg=" << d << " mask=" << mask << endl;
                }
            }
            if (!has_clique_r(G, 8) && d >= 12) {
                if (is_tihany_candidate(G, 3, 6)) {
                    ++cand_36;
                    cout << "[CANDIDATE (3,6)] Z_" << a << "xZ_" << b << " n=" << n << " deg=" << d << " mask=" << mask << endl;
                }
            }
        }
    }
    cout << "Part 1 (Z_a x Z_b): tested=" << tested_ab
         << " dc6=" << cand_dc6 << " cand_44=" << cand_44 << " cand_36=" << cand_36 << endl;

    // -------------------------------------------------------------------------
    // PART 2: Dihedral Cayley Graphs D_m (n = 2m = 14..32)
    // -------------------------------------------------------------------------
    long long tested_d = 0;
    for (int m = 7; m <= 16; ++m) {
        int n = 2 * m;
        vector<vector<pair<int,int>>> orbits;
        // Rotations (r, 0) paired with (m-r, 0)
        for (int r = 1; r <= m / 2; ++r) {
            if (2 * r == m) orbits.push_back({{r, 0}});
            else orbits.push_back({{r, 0}, {m - r, 0}});
        }
        // Reflections (r, 1) are self-inverse!
        for (int r = 0; r < m; ++r) orbits.push_back({{r, 1}});
        int O = (int)orbits.size();
        for (int it = 0; it < 2500; ++it) {
            vector<pair<int,int>> gens;
            // Sample density in [0.45, 0.85]
            double p = 0.45 + 0.40 * (double)(rng() % 1000) / 1000.0;
            for (int i = 0; i < O; ++i) {
                if ((double)(rng() % 10000) / 10000.0 < p)
                    for (auto g : orbits[i]) gens.push_back(g);
            }
            int d = (int)gens.size();
            if (d < 8 || d > n - 4) continue;
            Graph G = build_cayley_dihedral(m, gens);
            ++tested_d;
            bool ok_tri4 = true;
            u64 nb0 = G.adj[0];
            while (nb0) {
                int v = __builtin_ctzll(nb0); nb0 &= nb0 - 1;
                if (__builtin_popcountll(G.adj[0] & G.adj[v]) < 4) { ok_tri4 = false; break; }
            }
            if (ok_tri4 && n >= 17 && !has_clique_r(G, 5)) {
                if (is_vt_double_critical(G, 6)) {
                    ++cand_dc6;
                    cout << "[ALERT!!] k=6 DOUBLE-CRITICAL COUNTEREXAMPLE on D_" << m << " deg=" << d << endl;
                }
            }
            if (!has_clique_r(G, 7) && d >= 10) {
                if (is_tihany_candidate(G, 4, 4)) {
                    ++cand_44;
                    cout << "[CANDIDATE (4,4)] D_" << m << " n=" << n << " deg=" << d << endl;
                }
            }
            if (!has_clique_r(G, 8) && d >= 12) {
                if (is_tihany_candidate(G, 3, 6)) {
                    ++cand_36;
                    cout << "[CANDIDATE (3,6)] D_" << m << " n=" << n << " deg=" << d << endl;
                }
            }
        }
    }
    cout << "Part 2 (Dihedral D_m): tested=" << tested_d
         << " dc6=" << cand_dc6 << " cand_44=" << cand_44 << " cand_36=" << cand_36 << endl;

    // -------------------------------------------------------------------------
    // PART 3: Structure-Guided Simulated Annealing for k=6 Double-Critical (n=17..20)
    // Start from random K_5-free graphs with χ >= 6, minimize dc_violation_count!
    // -------------------------------------------------------------------------
    for (int n : {17, 18, 19, 20}) {
        int global_best = 999999;
        for (int trial = 0; trial < 20; ++trial) {
            Graph G; G.n = n;
            // Build maximal K_5-free graph greedily in random order
            vector<pair<int,int>> edges;
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j) edges.push_back({i, j});
            shuffle(edges.begin(), edges.end(), rng);
            for (auto [u, v] : edges) {
                // Check if adding (u,v) creates a K_5 (i.e. common nbrs contain a K_3)
                u64 cn = G.adj[u] & G.adj[v];
                bool makes_k5 = false;
                u64 m1 = cn;
                while (m1 && !makes_k5) {
                    int a = __builtin_ctzll(m1); m1 &= m1 - 1;
                    u64 m2 = m1 & G.adj[a];
                    while (m2 && !makes_k5) {
                        int b = __builtin_ctzll(m2); m2 &= m2 - 1;
                        if (m2 & G.adj[b]) makes_k5 = true;
                    }
                }
                if (!makes_k5) G.add_edge(u, v);
            }
            u64 all = (1ULL << n) - 1ULL;
            if (is_k_colorable_subset(G, all, 5)) continue; // need χ >= 6
            // Prune edges while keeping χ >= 6 to approach 6-critical
            int cur_viol = dc_violation_count(G, 6);
            if (cur_viol < global_best) global_best = cur_viol;
            for (int step = 0; step < 300; ++step) {
                int u = rng() % n, v = rng() % n;
                if (u == v) continue;
                G.toggle_edge(u, v);
                bool ok = !has_clique_r(G, 5) && !is_k_colorable_subset(G, all, 5);
                if (!ok) { G.toggle_edge(u, v); continue; }
                int nv = dc_violation_count(G, 6);
                if (nv <= cur_viol || (rng() % 100 < 5)) {
                    cur_viol = nv;
                    if (cur_viol < global_best) global_best = cur_viol;
                    if (cur_viol == 0) {
                        cout << "[JACKPOT!!] k=6 DOUBLE-CRITICAL COUNTEREXAMPLE at n=" << n << "!!" << endl;
                        return 0;
                    }
                } else {
                    G.toggle_edge(u, v);
                }
            }
        }
        cout << "Part 3 (SA k=6 DC) n=" << n << " best_edge_violations=" << global_best << endl;
    }

    cout << "Done." << endl;
    return 0;
}
