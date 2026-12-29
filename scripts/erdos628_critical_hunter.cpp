#include <bits/stdc++.h>
using namespace std;

// =============================================================================
// Erdős Problem #628 — Critical-Pruned Counterexample Hunter (C++20)
//
// Generates genuine k-EDGE-CRITICAL K_r-free graphs (by maximal K_r-free
// construction + greedy edge-critical pruning) and tests:
//   1. k = 6 Double-Critical (n = 17..22, K_5-free, 6-edge-critical):
//      tracks minimum # of violating edges (0 = COUNTEREXAMPLE!)
//   2. (4, 4) Tihany (n = 12..18, K_7-free, 7-edge-critical):
//      checks if ANY graph avoids all clique (4,4)-splits (0 splits = CANDIDATE!)
//   3. (3, 6) Tihany (n = 13..18, K_8-free, 8-edge-critical):
//      checks if ANY graph avoids all clique (3,6)-splits!
// =============================================================================

using u64 = uint64_t;

struct Graph {
    int n = 0;
    u64 adj[64]{};
    void add_edge(int u, int v) { adj[u] |= (1ULL << v); adj[v] |= (1ULL << u); }
    void del_edge(int u, int v) { adj[u] &= ~(1ULL << v); adj[v] &= ~(1ULL << u); }
    bool has_edge(int u, int v) const { return (adj[u] >> v) & 1ULL; }
    int num_edges() const {
        int s = 0; for (int i = 0; i < n; ++i) s += __builtin_popcountll(adj[i]); return s / 2;
    }
};

bool is_k_col(const Graph& G, u64 active, int k) {
    if (k <= 0) return active == 0;
    if (k == 1) {
        u64 m = active;
        while (m) { int u = __builtin_ctzll(m); m &= m - 1; if (G.adj[u] & active) return false; }
        return true;
    }
    if (k == 2) {
        u64 rem = active; int col[64];
        while (rem) {
            int s = __builtin_ctzll(rem); u64 q0 = 1ULL << s, q1 = 0; rem ^= q0; col[s] = 0;
            while (q0 || q1) {
                if (q0) {
                    int u = __builtin_ctzll(q0); q0 &= q0 - 1;
                    u64 nb = G.adj[u] & active, seen = nb & ~rem;
                    while (seen) { int v = __builtin_ctzll(seen); seen &= seen - 1; if (col[v] == 0) return false; }
                    u64 nw = nb & rem; rem ^= nw; q1 |= nw;
                    while (nw) { int v = __builtin_ctzll(nw); nw &= nw - 1; col[v] = 1; }
                } else {
                    int u = __builtin_ctzll(q1); q1 &= q1 - 1;
                    u64 nb = G.adj[u] & active, seen = nb & ~rem;
                    while (seen) { int v = __builtin_ctzll(seen); seen &= seen - 1; if (col[v] == 1) return false; }
                    u64 nw = nb & rem; rem ^= nw; q0 |= nw;
                    while (nw) { int v = __builtin_ctzll(nw); nw &= nw - 1; col[v] = 0; }
                }
            }
        }
        return true;
    }
    int used[64]{};
    function<bool(u64, int)> dfs = [&](u64 rem, int max_c) -> bool {
        if (!rem) return true;
        int bv = -1, bs = -1, bd = -1;
        u64 m = rem;
        while (m) {
            int v = __builtin_ctzll(m); m &= m - 1;
            int sat = __builtin_popcount(used[v]);
            if (sat >= k) return false;
            if (sat > bs || (sat == bs && __builtin_popcountll(G.adj[v] & rem) > bd)) {
                bs = sat; bd = __builtin_popcountll(G.adj[v] & rem); bv = v;
            }
        }
        int lim = min(k, max_c + 1), forb = used[bv];
        u64 nrem = rem ^ (1ULL << bv), nb = G.adj[bv] & nrem;
        for (int c = 0; c < lim; ++c) {
            if (forb & (1 << c)) continue;
            int sv[64], sc = 0; u64 t = nb;
            while (t) {
                int u = __builtin_ctzll(t); t &= t - 1;
                if (!(used[u] & (1 << c))) { used[u] |= (1 << c); sv[sc++] = u; }
            }
            if (dfs(nrem, max(max_c, c + 1))) return true;
            for (int i = 0; i < sc; ++i) used[sv[i]] ^= (1 << c);
        }
        return false;
    };
    return dfs(active, 0);
}

bool has_clique_in(const Graph& G, u64 cand, int need) {
    if (need == 0) return true;
    if (__builtin_popcountll(cand) < need) return false;
    while (cand) {
        if (__builtin_popcountll(cand) < need) return false;
        int v = __builtin_ctzll(cand); cand ^= (1ULL << v);
        if (has_clique_in(G, cand & G.adj[v], need - 1)) return true;
    }
    return false;
}

bool has_clique_ab_split(const Graph& G, int a, int b) {
    u64 all = (1ULL << G.n) - 1ULL;
    function<bool(u64, u64, int)> dfs = [&](u64 ch, u64 cand, int need) -> bool {
        if (need == 0) return !is_k_col(G, all ^ ch, b - 1);
        if (__builtin_popcountll(cand) < need) return false;
        while (cand) {
            if (__builtin_popcountll(cand) < need) return false;
            int v = __builtin_ctzll(cand); cand ^= (1ULL << v);
            if (dfs(ch | (1ULL << v), cand & G.adj[v], need - 1)) return true;
        }
        return false;
    };
    return dfs(0, all, a);
}

// Build a random k-edge-critical K_r-free graph on <= n vertices (pruning edges + isolated vertices)
bool build_critical_Kr_free(int n, int k, int r, mt19937_64& rng, Graph& out) {
    Graph G; G.n = n;
    vector<pair<int,int>> es;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j) es.push_back({i, j});
    shuffle(es.begin(), es.end(), rng);
    for (auto [u, v] : es) {
        if (!has_clique_in(G, G.adj[u] & G.adj[v], r - 2)) G.add_edge(u, v);
    }
    u64 all = (1ULL << n) - 1ULL;
    if (is_k_col(G, all, k - 1)) return false;
    // Prune edges in random order while keeping χ >= k
    vector<pair<int,int>> cur;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if (G.has_edge(i, j)) cur.push_back({i, j});
    shuffle(cur.begin(), cur.end(), rng);
    for (auto [u, v] : cur) {
        G.del_edge(u, v);
        if (is_k_col(G, all, k - 1)) G.add_edge(u, v);
    }
    // Compact active (non-isolated) vertices
    int id[64], idx = 0;
    for (int i = 0; i < n; ++i) if (G.adj[i]) id[idx++] = i;
    out = Graph(); out.n = idx;
    for (int i = 0; i < idx; ++i)
        for (int j = i + 1; j < idx; ++j)
            if (G.has_edge(id[i], id[j])) out.add_edge(i, j);
    return out.n >= k + 2;
}

int main() {
    mt19937_64 rng(998244353ULL);
    cout << "=== Critical-Pruned Counterexample Hunter ===" << endl;

    // 1. 6-edge-critical K_5-free graphs for k=6 Double-Critical
    for (int n : {17, 18, 19, 20}) {
        int built = 0, best_viol = 999999, best_n = 0, best_e = 0;
        for (int t = 0; t < 80; ++t) {
            Graph G;
            if (!build_critical_Kr_free(n, 6, 5, rng, G)) continue;
            ++built;
            u64 all = (1ULL << G.n) - 1ULL;
            int viol = 0, e = 0;
            for (int u = 0; u < G.n; ++u)
                for (int v = u + 1; v < G.n; ++v) if (G.has_edge(u, v)) {
                    ++e;
                    if (!is_k_col(G, all ^ (1ULL << u) ^ (1ULL << v), 4)) ++viol;
                }
            if (viol < best_viol) { best_viol = viol; best_n = G.n; best_e = e; }
            if (viol == 0) {
                cout << "[JACKPOT!!] k=6 DOUBLE-CRITICAL COUNTEREXAMPLE n=" << G.n << " e=" << e << endl;
                return 0;
            }
        }
        cout << "k=6 DC (seed n=" << n << "): built=" << built
             << " best_viol=" << best_viol << "/" << best_e << " (at n=" << best_n << ")" << endl;
    }

    // 2. 7-edge-critical K_7-free graphs for (4, 4) Tihany
    int built44 = 0, cand44 = 0;
    for (int n : {13, 14, 15, 16}) {
        for (int t = 0; t < 40; ++t) {
            Graph G;
            if (!build_critical_Kr_free(n, 7, 7, rng, G)) continue;
            ++built44;
            if (!has_clique_ab_split(G, 4, 4)) {
                ++cand44;
                cout << "[CANDIDATE (4,4)!!] n=" << G.n << " e=" << G.num_edges() << endl;
            }
        }
    }
    cout << "(4,4) Tihany critical hunt: built=" << built44 << " no_clique_split_candidates=" << cand44 << endl;

    // 3. 8-edge-critical K_8-free graphs for (3, 6) Tihany
    int built36 = 0, cand36 = 0;
    for (int n : {14, 15, 16}) {
        for (int t = 0; t < 30; ++t) {
            Graph G;
            if (!build_critical_Kr_free(n, 8, 8, rng, G)) continue;
            ++built36;
            if (!has_clique_ab_split(G, 3, 6) && !has_clique_ab_split(G, 6, 3)) {
                ++cand36;
                cout << "[CANDIDATE (3,6)!!] n=" << G.n << " e=" << G.num_edges() << endl;
            }
        }
    }
    cout << "(3,6) Tihany critical hunt: built=" << built36 << " no_clique_split_candidates=" << cand36 << endl;
    return 0;
}
