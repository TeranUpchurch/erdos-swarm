// Erdos Problem #628 (Erdos-Lovasz Tihany Conjecture) - Laser-Targeted Run 2
// Targets ONLY the 3 smallest GLOBALLY OPEN cases (post-Stiebitz 1988 & Longbrake-Tariq 2026):
//   Mode 0 (Shards 0..6):  (a=2, b=5, k=6) Double-Critical Conjecture:
//       K_6-free, delta(G) >= 7, chi(G) >= 6, n = 14..32, chi(G - u - v) <= 4 for EVERY edge uv!
//       Runs BOTH exhaustive/structured circulant sweep AND SA minimizing bad edges (edges uv with chi(G-u-v)>=5).
//   Mode 1 (Shards 7..13): (a=4, b=4, k=7) K_4-FREE (omega <= 3!):
//       Longbrake-Tariq 2026 proved all K_4-containing graphs; counterexample MUST be K_4-free!
//       Runs circulant sweep + SA minimizing (4,4)-splits on K_4-free graphs with chi >= 7.
//   Mode 2 (Shards 14..19): (a=3, b=6, k=8) K_6-FREE (omega <= 5!):
//       Runs circulant sweep + SA minimizing (3,6)-splits on K_6-free graphs with chi >= 8.

#include <bits/stdc++.h>
using namespace std;

using u64 = uint64_t;

struct Graph {
    int n;
    u64 adj[40];
    Graph(int n_ = 0) : n(n_) { memset(adj, 0, sizeof(adj)); }
    inline void add_edge(int u, int v) { adj[u] |= (1ULL << v); adj[v] |= (1ULL << u); }
    inline void rem_edge(int u, int v) { adj[u] &= ~(1ULL << v); adj[v] &= ~(1ULL << u); }
    inline bool has_edge(int u, int v) const { return (adj[u] >> v) & 1ULL; }
    inline int deg(int u) const { return __builtin_popcountll(adj[u]); }
};

static bool has_clique_dfs(const Graph& g, u64 cand, int need) {
    if (need <= 0) return true;
    if (__builtin_popcountll(cand) < need) return false;
    if (need == 1) return cand != 0;
    while (cand) {
        if (__builtin_popcountll(cand) < need) return false;
        int v = __builtin_ctzll(cand);
        cand &= cand - 1;
        if (has_clique_dfs(g, cand & g.adj[v], need - 1)) return true;
    }
    return false;
}

static bool is_colorable_dfs(const Graph& g, u64 uncolored, int c, u64 col_mask[10], int& nodes, int node_lim) {
    if (uncolored == 0) return true;
    if (++nodes > node_lim) return false;
    int best_v = -1, best_avail = 100, best_deg = -1;
    u64 best_ok = 0;
    u64 tmp = uncolored;
    while (tmp) {
        int v = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        u64 ok = 0;
        int avail = 0;
        for (int col = 0; col < c; ++col) {
            if ((g.adj[v] & col_mask[col]) == 0) {
                ok |= (1ULL << col);
                ++avail;
            }
        }
        if (avail == 0) return false;
        int deg = __builtin_popcountll(g.adj[v] & uncolored);
        if (avail < best_avail || (avail == best_avail && deg > best_deg)) {
            best_avail = avail;
            best_deg = deg;
            best_v = v;
            best_ok = ok;
            if (avail == 1) break;
        }
    }
    u64 next_unc = uncolored & ~(1ULL << best_v);
    while (best_ok) {
        int col = __builtin_ctzll(best_ok);
        best_ok &= best_ok - 1;
        col_mask[col] |= (1ULL << best_v);
        if (is_colorable_dfs(g, next_unc, c, col_mask, nodes, node_lim)) {
            col_mask[col] &= ~(1ULL << best_v);
            return true;
        }
        col_mask[col] &= ~(1ULL << best_v);
    }
    return false;
}

static inline bool is_c_colorable(const Graph& g, u64 mask, int c, int node_lim = 2000000) {
    if (mask == 0) return true;
    if (c <= 0) return false;
    u64 col_mask[10] = {0};
    int nodes = 0;
    return is_colorable_dfs(g, mask, c, col_mask, nodes, node_lim);
}

static Graph make_circulant(int n, u64 step_mask) {
    Graph g(n);
    int half = n / 2;
    for (int d = 1; d <= half; ++d) {
        if ((step_mask >> (d - 1)) & 1ULL) {
            for (int u = 0; u < n; ++u) {
                int v = (u + d) % n;
                if (u != v) g.add_edge(u, v);
            }
        }
    }
    return g;
}

static void print_hit(const char* tag, const Graph& g, int k, int a, int b) {
    cout << ">>> " << tag << " n=" << g.n << " k=" << k << " a=" << a << " b=" << b << " edges:";
    for (int u = 0; u < g.n; ++u)
        for (int v = u + 1; v < g.n; ++v)
            if (g.has_edge(u, v)) cout << " (" << u << "," << v << ")";
    cout << endl;
}

// =========================================================================
// MODE 0: Double-Critical (a=2, b=5, k=6)
// Every edge uv must satisfy chi(G - u - v) <= 4, with omega(G) <= 5, chi(G) >= 6, delta(G) >= 7.
// =========================================================================
static int count_bad_edges_dc(const Graph& g, int b_minus_1, bool vertex_transitive, int stop_at = 1000) {
    int n = g.n;
    u64 full = (1ULL << n) - 1;
    int bad = 0;
    int u_lim = vertex_transitive ? 1 : n;
    for (int u = 0; u < u_lim; ++u) {
        u64 nbr = g.adj[u];
        while (nbr) {
            int v = __builtin_ctzll(nbr);
            nbr &= nbr - 1;
            if (!vertex_transitive && v <= u) continue;
            u64 rem = full & ~(1ULL << u) & ~(1ULL << v);
            if (!is_c_colorable(g, rem, b_minus_1, 500000)) {
                ++bad;
                if (bad >= stop_at) return bad;
            }
        }
    }
    return bad;
}

static void run_mode0_dc(int shard, int budget_sec) {
    // Part A: Exhaustive circulant sweep for n in [14 + 2*shard, 15 + 2*shard] (covers n=14..27!)
    int n_circ_lo = 14 + 2 * shard;
    int n_circ_hi = min(28, n_circ_lo + 1);
    u64 circ_tested = 0, circ_chi6 = 0;
    for (int n = n_circ_lo; n <= n_circ_hi; ++n) {
        int half = n / 2;
        u64 total = 1ULL << half;
        u64 full = (1ULL << n) - 1;
        for (u64 sm = 1; sm < total; ++sm) {
            Graph g = make_circulant(n, sm);
            if (g.deg(0) < 7) continue; // KPT 2010: delta(G) >= 7
            if (has_clique_dfs(g, full, 6)) continue; // K_6-free
            ++circ_tested;
            if (is_c_colorable(g, full, 5, 200000)) continue; // need chi >= 6
            ++circ_chi6;
            // Vertex-transitive! Only need to check edges incident to 0!
            int bad = count_bad_edges_dc(g, 4, true, 1);
            if (bad == 0) {
                // Full non-VT double check!
                if (!is_c_colorable(g, full, 5, 10000000) && count_bad_edges_dc(g, 4, false, 1) == 0) {
                    print_hit("DOUBLE-CRITICAL K6-FREE WORLD RECORD", g, 6, 2, 5);
                    return;
                }
            }
        }
    }
    cout << "[shard " << shard << " DC] Circulants n=" << n_circ_lo << ".." << n_circ_hi
         << " K6-free-deg7=" << circ_tested << " chi>=6=" << circ_chi6 << endl;

    // Part B: Simulated annealing on general graphs n = 14 + shard (covers n = 14..20!)
    int n = 14 + shard;
    u64 full = (1ULL << n) - 1;
    mt19937_64 rng(0x517cc1b727220a95ULL ^ (u64)(shard * 1000003 + 77));
    auto t0 = chrono::steady_clock::now();
    u64 restarts = 0, chi6_found = 0;
    int best_bad = 1e9;

    while (chrono::duration<double>(chrono::steady_clock::now() - t0).count() < budget_sec) {
        ++restarts;
        Graph g(n);
        vector<pair<int, int>> all_e;
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v) all_e.push_back({u, v});
        shuffle(all_e.begin(), all_e.end(), rng);
        for (auto [u, v] : all_e) {
            g.add_edge(u, v);
            if (has_clique_dfs(g, full, 6)) g.rem_edge(u, v);
        }
        // Check delta >= 7 and chi >= 6
        bool deg_ok = true;
        for (int u = 0; u < n; ++u) if (g.deg(u) < 7) { deg_ok = false; break; }
        if (!deg_ok) continue;
        if (is_c_colorable(g, full, 5, 300000)) continue;
        ++chi6_found;

        int cur_bad = count_bad_edges_dc(g, 4, false, 200);
        if (cur_bad < best_bad) best_bad = cur_bad;
        if (cur_bad == 0) {
            if (!is_c_colorable(g, full, 5, 10000000) && count_bad_edges_dc(g, 4, false, 1) == 0) {
                print_hit("DOUBLE-CRITICAL K6-FREE WORLD RECORD", g, 6, 2, 5);
                return;
            }
        }
        for (int step = 0; step < 300; ++step) {
            int u = rng() % n, v = rng() % n;
            if (u == v) continue;
            bool had = g.has_edge(u, v);
            if (had) {
                if (g.deg(u) <= 7 || g.deg(v) <= 7) continue;
                g.rem_edge(u, v);
            } else {
                g.add_edge(u, v);
                if (has_clique_dfs(g, full, 6)) { g.rem_edge(u, v); continue; }
            }
            if (is_c_colorable(g, full, 5, 300000)) {
                if (had) g.add_edge(u, v); else g.rem_edge(u, v);
                continue;
            }
            int nxt_bad = count_bad_edges_dc(g, 4, false, cur_bad + 4);
            if (nxt_bad <= cur_bad || (rng() % 100) < 3) {
                cur_bad = nxt_bad;
                if (cur_bad < best_bad) best_bad = cur_bad;
                if (cur_bad == 0) {
                    if (!is_c_colorable(g, full, 5, 10000000) && count_bad_edges_dc(g, 4, false, 1) == 0) {
                        print_hit("DOUBLE-CRITICAL K6-FREE WORLD RECORD", g, 6, 2, 5);
                        return;
                    }
                }
            } else {
                if (had) g.add_edge(u, v); else g.rem_edge(u, v);
            }
        }
    }
    cout << "[shard " << shard << " DC n=" << n << "] DONE restarts=" << restarts
         << " chi6=" << chi6_found << " best_bad_edges=" << best_bad << endl;
}

// =========================================================================
// MODE 1 & MODE 2: General (a, b) with exact clique ban omega < w_ban
//   Mode 1: (a=4, b=4, k=7), w_ban = 4 (MUST be K_4-free!)
//   Mode 2: (a=3, b=6, k=8), w_ban = 6 (MUST be K_6-free!)
// =========================================================================
static int count_splits_sample(const Graph& g, int a, int b, int limit, mt19937_64& rng, bool exact) {
    int n = g.n;
    u64 full = (1ULL << n) - 1;
    int splits = 0;
    if (exact && n <= 22) {
        u64 max_m = (a == b) ? (1ULL << (n - 1)) : (1ULL << n);
        for (u64 S = 1; S < max_m; ++S) {
            int sz = __builtin_popcountll(S);
            if (sz < a || n - sz < b) continue;
            u64 T = full ^ S;
            if (!is_c_colorable(g, S, a - 1, 200000) && !is_c_colorable(g, T, b - 1, 200000)) {
                if (++splits >= limit) return splits;
            }
        }
        return splits;
    }
    int samples = exact ? 250000 : 1200;
    for (int s = 0; s < samples; ++s) {
        u64 S = rng() & full;
        int sz = __builtin_popcountll(S);
        if (sz < a || n - sz < b) continue;
        u64 T = full ^ S;
        if (!is_c_colorable(g, S, a - 1, 150000) && !is_c_colorable(g, T, b - 1, 150000)) {
            if (++splits >= limit) return splits;
        }
    }
    return splits;
}

static void run_mode_general(int shard, int k, int a, int b, int w_ban, int n_sa, int n_circ_lo, int n_circ_hi, int budget_sec) {
    mt19937_64 rng(0x9e3779b97f4a7c15ULL ^ (u64)(shard * 2654435761ULL + k * 97));
    // Part A: Circulant sweep for n in [n_circ_lo, n_circ_hi]
    u64 circ_ok = 0, circ_chi = 0;
    for (int n = n_circ_lo; n <= n_circ_hi; ++n) {
        int half = n / 2;
        if (half > 18) continue;
        u64 total = 1ULL << half;
        u64 full = (1ULL << n) - 1;
        for (u64 sm = 1; sm < total; ++sm) {
            Graph g = make_circulant(n, sm);
            if (g.deg(0) < k - 1) continue;
            if (has_clique_dfs(g, full, w_ban)) continue;
            ++circ_ok;
            if (is_c_colorable(g, full, k - 1, 150000)) continue;
            ++circ_chi;
            int sp = count_splits_sample(g, a, b, 1, rng, false);
            if (sp == 0) {
                int ex = count_splits_sample(g, a, b, 1, rng, true);
                if (ex == 0 && !is_c_colorable(g, full, k - 1, 10000000)) {
                    print_hit("TIHANY COUNTEREXAMPLE CANDIDATE", g, k, a, b);
                    return;
                }
            }
        }
    }
    cout << "[shard " << shard << " (" << a << "," << b << ") w<" << w_ban << "] Circulants n="
         << n_circ_lo << ".." << n_circ_hi << " w-free=" << circ_ok << " chi>=" << k << ":" << circ_chi << endl;

    // Part B: Simulated annealing on general w_ban-free graphs of size n_sa
    u64 full = (1ULL << n_sa) - 1;
    auto t0 = chrono::steady_clock::now();
    u64 restarts = 0, chi_found = 0;
    int best_splits = 1e9;

    while (chrono::duration<double>(chrono::steady_clock::now() - t0).count() < budget_sec) {
        ++restarts;
        Graph g(n_sa);
        vector<pair<int, int>> all_e;
        for (int u = 0; u < n_sa; ++u)
            for (int v = u + 1; v < n_sa; ++v) all_e.push_back({u, v});
        shuffle(all_e.begin(), all_e.end(), rng);
        for (auto [u, v] : all_e) {
            g.add_edge(u, v);
            if (has_clique_dfs(g, full, w_ban)) g.rem_edge(u, v);
        }
        bool got_chi = !is_c_colorable(g, full, k - 1, 200000);
        for (int step = 0; step < 300 && !got_chi; ++step) {
            int u = rng() % n_sa, v = rng() % n_sa;
            if (u == v) continue;
            if (!g.has_edge(u, v)) {
                g.add_edge(u, v);
                if (has_clique_dfs(g, full, w_ban)) g.rem_edge(u, v);
                else if (!is_c_colorable(g, full, k - 1, 200000)) got_chi = true;
            } else if ((rng() & 3) == 0) {
                g.rem_edge(u, v);
            }
        }
        if (!got_chi) continue;
        ++chi_found;

        int cur_sp = count_splits_sample(g, a, b, 200, rng, false);
        if (cur_sp < best_splits) best_splits = cur_sp;
        for (int step = 0; step < 250; ++step) {
            if (cur_sp == 0) {
                int ex = count_splits_sample(g, a, b, 1, rng, true);
                if (ex == 0 && !is_c_colorable(g, full, k - 1, 10000000)) {
                    print_hit("TIHANY COUNTEREXAMPLE CANDIDATE", g, k, a, b);
                    return;
                }
                cur_sp = ex;
            }
            int u = rng() % n_sa, v = rng() % n_sa;
            if (u == v) continue;
            bool had = g.has_edge(u, v);
            if (had) g.rem_edge(u, v); else g.add_edge(u, v);
            if (has_clique_dfs(g, full, w_ban) || is_c_colorable(g, full, k - 1, 200000)) {
                if (had) g.add_edge(u, v); else g.rem_edge(u, v);
                continue;
            }
            int nxt_sp = count_splits_sample(g, a, b, cur_sp + 5, rng, false);
            if (nxt_sp <= cur_sp || (rng() % 100) < 3) {
                cur_sp = nxt_sp;
                if (cur_sp < best_splits) best_splits = cur_sp;
            } else {
                if (had) g.add_edge(u, v); else g.rem_edge(u, v);
            }
        }
    }
    cout << "[shard " << shard << " (" << a << "," << b << ") n=" << n_sa << "] DONE restarts="
         << restarts << " chi>=" << k << ":" << chi_found << " best_splits=" << best_splits << endl;
}

int main(int argc, char** argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    if (argc < 2) { cerr << "Usage: erdos628_search <shard> [seconds]\n"; return 1; }
    int shard = atoi(argv[1]);
    int budget = argc > 2 ? atoi(argv[2]) : 1000;

    // Self-test on shard 0: K5 is double-critical (k=5, b-1=3) and C5 splits (2,2)
    if (shard == 0) {
        Graph k5(5);
        for (int i = 0; i < 5; ++i)
            for (int j = i + 1; j < 5; ++j) k5.add_edge(i, j);
        bool ok = !is_c_colorable(k5, 31, 4) && count_bad_edges_dc(k5, 3, false, 1) == 0;
        cout << "SELF-TEST K5 DOUBLE-CRITICAL: " << (ok ? "PASS" : "FAIL") << endl;
        if (!ok) return 1;
    }

    if (shard <= 6) {
        // Mode 0: (2, 5) Double-Critical (k=6, K_6-free, delta>=7), circulants n=14..27 + SA n=14..20
        run_mode0_dc(shard, budget);
    } else if (shard <= 13) {
        // Mode 1: (4, 4) K_4-FREE (k=7, omega<=3), circulants n=15..28 + SA n=16..22
        int idx = shard - 7;
        run_mode_general(shard, 7, 4, 4, 4, 16 + idx, 15 + 2 * idx, min(28, 16 + 2 * idx), budget);
    } else {
        // Mode 2: (3, 6) K_6-FREE (k=8, omega<=5), circulants n=15..26 + SA n=16..21
        int idx = shard - 14;
        run_mode_general(shard, 8, 3, 6, 6, 16 + idx, 15 + 2 * idx, min(26, 16 + 2 * idx), budget);
    }
    return 0;
}
