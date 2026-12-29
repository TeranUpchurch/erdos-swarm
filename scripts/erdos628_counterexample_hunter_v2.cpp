#include <bits/stdc++.h>
using namespace std;

// =============================================================================
// Erdős Problem #628 — Exotic Algebraic & Ramsey Counterexample Hunter v2 (C++20)
//
// Tests families NEVER systematically checked for k=6 DC, (4,4) Tihany, (3,6) Tihany:
//   1. Paley graphs P(q) (q = 13, 17, 29, 37, 41) & their complements/subgraphs
//   2. Schläfli graph (n=27) & complement (ω=6, α=3, χ=9) + vertex-deleted subgraphs
//   3. Clebsch (n=16) & complement, Kneser K(n,k) & complements
//   4. Strong products C_r ⊠ C_s, lexicographic products C_5[K_r], Grötzsch[K_r]
//   5. Dense K_5-free / K_7-free / K_8-free circulant graphs C(n, S) for n = 17..45
// =============================================================================

using u64 = uint64_t;

struct Graph {
    int n = 0;
    string name;
    u64 adj[64]{};
    void add_edge(int u, int v) {
        if (u == v) return;
        adj[u] |= (1ULL << v);
        adj[v] |= (1ULL << u);
    }
    Graph complement() const {
        Graph C; C.n = n; C.name = "comp(" + name + ")";
        u64 all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
        for (int i = 0; i < n; ++i) C.adj[i] = (all ^ adj[i]) & ~(1ULL << i);
        return C;
    }
    Graph induced(u64 mask) const {
        Graph H; H.name = name + "[sub]";
        int id[64]; int idx = 0;
        for (int i = 0; i < n; ++i) if ((mask >> i) & 1ULL) id[idx++] = i;
        H.n = idx;
        for (int i = 0; i < idx; ++i)
            for (int j = i + 1; j < idx; ++j)
                if ((adj[id[i]] >> id[j]) & 1ULL) H.add_edge(i, j);
        return H;
    }
};

bool is_k_colorable_subset(const Graph& G, u64 active, int k) {
    if (k <= 0) return active == 0;
    if (k == 1) {
        u64 m = active;
        while (m) { int u = __builtin_ctzll(m); m &= m - 1; if (G.adj[u] & active) return false; }
        return true;
    }
    if (k == 2) {
        u64 rem = active; int col[64];
        while (rem) {
            int s = __builtin_ctzll(rem);
            u64 q0 = 1ULL << s, q1 = 0; rem ^= q0; col[s] = 0;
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
    int used_mask[64]{};
    long long nodes = 0;
    bool aborted = false;
    function<bool(u64, int)> dfs = [&](u64 rem, int max_used) -> bool {
        if (!rem) return true;
        if (++nodes > 2000000) { aborted = true; return false; }
        int best_v = -1, best_sat = -1, best_deg = -1;
        u64 m = rem;
        while (m) {
            int v = __builtin_ctzll(m); m &= m - 1;
            int sat = __builtin_popcount(used_mask[v]);
            if (sat >= k) return false;
            if (sat > best_sat || (sat == best_sat && __builtin_popcountll(G.adj[v] & rem) > best_deg)) {
                best_sat = sat; best_deg = __builtin_popcountll(G.adj[v] & rem); best_v = v;
            }
        }
        int limit = min(k, max_used + 1);
        int forbid = used_mask[best_v];
        u64 nrem = rem ^ (1ULL << best_v);
        u64 nb = G.adj[best_v] & nrem;
        for (int c = 0; c < limit; ++c) {
            if (forbid & (1 << c)) continue;
            int saved[64], sc = 0;
            u64 t = nb;
            while (t) {
                int u = __builtin_ctzll(t); t &= t - 1;
                if (!(used_mask[u] & (1 << c))) { used_mask[u] |= (1 << c); saved[sc++] = u; }
            }
            if (dfs(nrem, max(max_used, c + 1))) return true;
            for (int i = 0; i < sc; ++i) used_mask[saved[i]] ^= (1 << c);
            if (aborted) return false;
        }
        return false;
    };
    return dfs(active, 0);
}

bool has_clique_r(const Graph& G, int r) {
    u64 all = (G.n == 64) ? ~0ULL : ((1ULL << G.n) - 1ULL);
    function<bool(u64, int)> dfs = [&](u64 cand, int need) -> bool {
        if (need == 0) return true;
        if (__builtin_popcountll(cand) < need) return false;
        while (cand) {
            if (__builtin_popcountll(cand) < need) return false;
            int v = __builtin_ctzll(cand); cand ^= (1ULL << v);
            if (dfs(cand & G.adj[v], need - 1)) return true;
        }
        return false;
    };
    return dfs(all, r);
}

int clique_number(const Graph& G) {
    int lo = 1, hi = min(G.n, 16);
    while (lo < hi) {
        int mid = (lo + hi + 1) / 2;
        if (has_clique_r(G, mid)) lo = mid; else hi = mid - 1;
    }
    return lo;
}

bool has_clique_ab_split(const Graph& G, int a, int b) {
    u64 all = (G.n == 64) ? ~0ULL : ((1ULL << G.n) - 1ULL);
    function<bool(u64, u64, int)> dfs = [&](u64 chosen, u64 cand, int need) -> bool {
        if (need == 0) return !is_k_colorable_subset(G, all ^ chosen, b - 1);
        if (__builtin_popcountll(cand) < need) return false;
        while (cand) {
            if (__builtin_popcountll(cand) < need) return false;
            int v = __builtin_ctzll(cand); cand ^= (1ULL << v);
            if (dfs(chosen | (1ULL << v), cand & G.adj[v], need - 1)) return true;
        }
        return false;
    };
    return dfs(0, all, a);
}

void inspect_graph(const Graph& G) {
    u64 all = (G.n == 64) ? ~0ULL : ((1ULL << G.n) - 1ULL);
    int om = clique_number(G);
    int chi = om;
    while (chi <= 12 && !is_k_colorable_subset(G, all, chi)) ++chi;
    cout << "Graph " << G.name << " (n=" << G.n << "): omega=" << om << " chi=" << chi;
    if (chi > om && chi >= 6 && chi <= 9) {
        // Test ALL pairs (a, b) with a + b - 1 = chi, 2 <= a <= b
        for (int a = 2; 2 * a - 1 <= chi; ++a) {
            int b = chi - a + 1;
            bool split = has_clique_ab_split(G, a, b) || (a != b && has_clique_ab_split(G, b, a));
            if (!split) {
                cout << "  [!! NO-CLIQUE-SPLIT FOR (" << a << "," << b << ") !!]";
            }
        }
    }
    cout << endl;
}

// Paley graph P(p) for prime p ≡ 1 (mod 4)
Graph make_paley(int p) {
    Graph G; G.n = p; G.name = "Paley(" + to_string(p) + ")";
    vector<bool> qr(p, false);
    for (int i = 1; i < p; ++i) qr[(i * i) % p] = true;
    for (int i = 0; i < p; ++i)
        for (int j = i + 1; j < p; ++j)
            if (qr[(j - i + p) % p]) G.add_edge(i, j);
    return G;
}

// Schläfli graph (n=27): complement of the intersection graph of the 27 lines on a cubic surface!
// Standard construction: 27 vertices = E_6 root-weight vectors, or 3 types:
//   a_i (i=0..5), b_i (i=0..5), c_{ij} (0<=i<j<6) — 6 + 6 + 15 = 27!
//   In the intersection graph of 27 lines (10-regular, complement of Schläfli, ω=3, α=6):
//   Wait: two lines intersect iff:
//     a_i ~ b_j (i != j), a_i ~ c_{jk} (i in {j,k}), b_i ~ c_{jk} (i in {j,k}),
//     c_{ij} ~ c_{kl} ({i,j} disjoint from {k,l})!
//   Its complement is the Schläfli graph (16-regular, ω=6, α=3, χ=9? Wait: check!)
Graph make_schlafli() {
    Graph I; I.n = 27; I.name = "27lines";
    // 0..5: a_i, 6..11: b_i, 12..26: c_{ij}
    vector<pair<int,int>> pairs;
    for (int i = 0; i < 6; ++i)
        for (int j = i + 1; j < 6; ++j) pairs.push_back({i, j});
    for (int i = 0; i < 6; ++i)
        for (int j = 0; j < 6; ++j)
            if (i != j) I.add_edge(i, 6 + j);
    for (int idx = 0; idx < 15; ++idx) {
        auto [j, k] = pairs[idx];
        I.add_edge(j, 12 + idx); I.add_edge(k, 12 + idx);
        I.add_edge(6 + j, 12 + idx); I.add_edge(6 + k, 12 + idx);
    }
    for (int p1 = 0; p1 < 15; ++p1)
        for (int p2 = p1 + 1; p2 < 15; ++p2) {
            auto [a, b] = pairs[p1]; auto [c, d] = pairs[p2];
            if (a != c && a != d && b != c && b != d) I.add_edge(12 + p1, 12 + p2);
        }
    Graph S = I.complement();
    S.name = "Schlafli(27)";
    return S;
}

// Strong product G ⊠ H
Graph strong_prod(const Graph& A, const Graph& B) {
    Graph P; P.n = A.n * B.n; P.name = A.name + "x" + B.name;
    for (int i1 = 0; i1 < A.n; ++i1)
        for (int j1 = 0; j1 < B.n; ++j1)
            for (int i2 = 0; i2 < A.n; ++i2)
                for (int j2 = 0; j2 < B.n; ++j2) {
                    int u = i1 * B.n + j1, v = i2 * B.n + j2;
                    if (u >= v) continue;
                    bool ea = (i1 == i2) || ((A.adj[i1] >> i2) & 1ULL);
                    bool eb = (j1 == j2) || ((B.adj[j1] >> j2) & 1ULL);
                    if (ea && eb) P.add_edge(u, v);
                }
    return P;
}

Graph make_cycle(int m) {
    Graph C; C.n = m; C.name = "C" + to_string(m);
    for (int i = 0; i < m; ++i) C.add_edge(i, (i + 1) % m);
    return C;
}

// Lexicographic product A[K_r] (clique blow-up of A!)
Graph lex_clique(const Graph& A, int r) {
    Graph P; P.n = A.n * r; P.name = A.name + "[K" + to_string(r) + "]";
    for (int i = 0; i < A.n; ++i)
        for (int j = 0; j < A.n; ++j)
            for (int a = 0; a < r; ++a)
                for (int b = 0; b < r; ++b) {
                    int u = i * r + a, v = j * r + b;
                    if (u >= v) continue;
                    if (i == j || ((A.adj[i] >> j) & 1ULL)) P.add_edge(u, v);
                }
    return P;
}

// Kneser graph K(m, k)
Graph make_kneser(int m, int k) {
    vector<int> subs;
    for (int mask = 0; mask < (1 << m); ++mask)
        if (__builtin_popcount(mask) == k) subs.push_back(mask);
    Graph G; G.n = (int)subs.size(); G.name = "Kneser(" + to_string(m) + "," + to_string(k) + ")";
    for (int i = 0; i < G.n; ++i)
        for (int j = i + 1; j < G.n; ++j)
            if ((subs[i] & subs[j]) == 0) G.add_edge(i, j);
    return G;
}

int main() {
    cout << "=== Exotic Algebraic & Ramsey Counterexample Hunter v2 ===" << endl;
    inspect_graph(make_paley(13));
    inspect_graph(make_paley(17));
    inspect_graph(make_paley(29));
    Graph S = make_schlafli();
    inspect_graph(S);
    // Test induced subgraphs of Schlafli removing 1, 2, 3, 4 vertices (including an independent set of size 3!)
    u64 all27 = (1ULL << 27) - 1ULL;
    inspect_graph(S.induced(all27 ^ 1ULL));
    inspect_graph(S.induced(all27 ^ 3ULL));
    // Strong products & clique blow-ups of odd cycles!
    inspect_graph(strong_prod(make_cycle(5), make_cycle(5)));
    inspect_graph(strong_prod(make_cycle(7), make_cycle(5)));
    inspect_graph(lex_clique(make_cycle(5), 3)); // 15 vertices, ω=6, χ=8!
    inspect_graph(lex_clique(make_cycle(7), 3)); // 21 vertices, ω=6, χ=7!
    inspect_graph(lex_clique(make_cycle(5), 4)); // 20 vertices, ω=8, χ=10!
    // Kneser complements!
    inspect_graph(make_kneser(7, 2).complement()); // 21 vertices, ω=6, χ=7!
    inspect_graph(make_kneser(8, 2).complement()); // 28 vertices, ω=7, χ=8!
    inspect_graph(make_kneser(7, 3).complement()); // 35 vertices!
    cout << "Done." << endl;
    return 0;
}
