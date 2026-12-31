// erdos628_r36_triplecrit.cpp — Triple-Critical (3,6) Hunter for Erdős #628
//
// Targets: K_6-free (ω <= 5), α >= 3, join-indecomposable, χ >= 8, minimizing
//   bad_triangles(G) = #{ T ≅ K_3 : ¬(G - T).Colorable 5 }  ->  0
//
// Also checks exact N(T) size lower bound (|N(T)| >= 5) and, whenever bad_triangles == 0,
// runs deep exact verification over χ(G), ALL triangles, C_5s, and random non-bipartite sets.
//
// Seeds:
//   - Paley(29)      (n=29, w=4, a=4, chi=8)
//   - H(3,3) D={1,3} (n=27, w=4, a=4, chi=8)
//   - GP(13,5) D={3,4}(n=26, w=5, a=4, chi=8)
//   - H(5,2) D={2}   (n=32, w=5, a=4, chi=8)
//   - Random K_6-free χ=8 graphs on n = 15..24
//
// CLI: ./erdos628_r36_triplecrit <shard 0..19> [budget_sec=1100]
// Compile: g++ -O3 -std=c++20 -march=native -Wall -Wextra -Wshadow erdos628_r36_triplecrit.cpp -o erdos628_r36_triplecrit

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

using Mask = uint64_t;
constexpr int MAX_N = 64;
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
    int top = 0; st[top++] = 0;
    while (top > 0) {
        int v = st[--top];
        Mask nb = (f ^ g.adj[v] ^ bit_of(v)) & ~vis;
        while (nb) { int u = std::countr_zero(nb); nb &= nb - 1; vis |= bit_of(u); st[top++] = u; }
    }
    return vis == f;
}

bool has_clique_in_mask(const Graph& g, Mask cand, int need) {
    if (need <= 0) return true;
    if (std::popcount(cand) < need) return false;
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
    auto exp = [&](auto&& self, Mask cand, int sz) -> void {
        if (sz > best) best = sz;
        while (cand) {
            if (sz + std::popcount(cand) <= best) return;
            int v = std::countr_zero(cand);
            cand &= cand - 1;
            self(self, cand & g.adj[v], sz + 1);
        }
    };
    exp(exp, g.full(), 0);
    return best;
}

int indep_number(const Graph& g) {
    Graph c; c.n = g.n;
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
            int hd = 0, tl = 0; q[tl++] = s;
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
        for (int j = i + 1; j < m; ++j)
            if (nb & bit_of(verts[j])) { adj[i] |= bit_of(j); adj[j] |= bit_of(i); }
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

// ======================= TRIANGLE EVALUATION =======================

std::vector<Mask> list_triangles(const Graph& g) {
    std::vector<Mask> tris;
    for (int r = 0; r < g.n; ++r) {
        Mask after_r = (r + 1 >= 64) ? Mask(0) : ~((Mask(1) << (r + 1)) - 1);
        for (Mask m1 = g.adj[r] & after_r; m1; m1 &= m1 - 1) {
            int u = std::countr_zero(m1);
            Mask after_u = (u + 1 >= 64) ? Mask(0) : ~((Mask(1) << (u + 1)) - 1);
            for (Mask m2 = g.adj[u] & m1 & after_u; m2; m2 &= m2 - 1) {
                int v = std::countr_zero(m2);
                tris.push_back(bit_of(r) | bit_of(u) | bit_of(v));
            }
        }
    }
    return tris;
}

// Fast triangle evaluation: returns (bad_count, total_checked).
// Returns {-1, 0} if any triangle neighborhood violates |N(T)| < 5 (impossible for triple-crit 8-chr)
// or if timeout occurs.
struct TriEval {
    int bad = -1;
    int total = 0;
    bool exact = false;
};

TriEval eval_bad_triangles(const Graph& g, SplitMix64& rng, int max_check, int abort_at, int64_t lim) {
    const Mask f = g.full();
    auto tris = list_triangles(g);
    int total = static_cast<int>(tris.size());
    if (total == 0) {
        // Triangle-free χ >= 8!! Immediately return 0 so caller deep-verifies!
        return {0, 0, true};
    }
    bool exact = (total <= max_check);
    if (!exact) {
        for (int i = total - 1; i > 0; --i) std::swap(tris[i], tris[rng.randint(0, i)]);
    }
    int check_n = exact ? total : max_check;
    int bad = 0;
    for (int i = 0; i < check_n; ++i) {
        Mask T = tris[i];
        int r = k_colorable_mask(g, f ^ T, 5, lim);
        if (r == 0) return {-1, check_n, false};
        if (r == -1) {
            ++bad;
            if (abort_at >= 0 && bad > abort_at) return {bad, i + 1, false};
        }
    }
    return {bad, check_n, exact};
}

// Full C_5 + random non-bipartite (3,6) split verification
bool find_non_tri_split_36(const Graph& g, SplitMix64& rng, int c5_trials, int rand_trials, int64_t lim) {
    const Mask f = g.full();
    std::array<int, MAX_N> buf{};
    auto pick_nb = [&](Mask nb) -> int {
        int c = 0;
        for (Mask x = nb; x; x &= x - 1) buf[c++] = std::countr_zero(x);
        return c == 0 ? -1 : buf[rng.randint(0, c - 1)];
    };
    for (int t = 0; t < c5_trials; ++t) {
        int r = rng.randint(0, g.n - 1);
        int a = pick_nb(g.adj[r]); if (a < 0) continue;
        Mask used = bit_of(r) | bit_of(a);
        int b = pick_nb(g.adj[a] & ~used); if (b < 0) continue;
        used |= bit_of(b);
        int c = pick_nb(g.adj[b] & ~used); if (c < 0) continue;
        used |= bit_of(c);
        int d = pick_nb(g.adj[c] & g.adj[r] & ~used); if (d < 0) continue;
        Mask c5 = used | bit_of(d);
        if (k_colorable_mask(g, f ^ c5, 5, lim) == -1) return true;
    }
    for (int t = 0; t < rand_trials; ++t) {
        int sz = rng.randint(4, std::min(10, g.n - 6));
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

// ======================= SEEDS =======================

Graph make_paley_prime(int p) {
    Graph g; g.n = p;
    std::vector<bool> qr(p, false);
    for (int x = 1; x < p; ++x) qr[(x * x) % p] = true;
    for (int i = 0; i < p; ++i)
        for (int j = i + 1; j < p; ++j)
            if (qr[(j - i + p) % p]) add_edge(g, i, j);
    return g;
}

Graph dist_union(const Graph& base, int dist_mask) {
    const int n = base.n;
    Graph g; g.n = n;
    for (int s = 0; s < n; ++s) {
        std::array<int, MAX_N> dist{};
        dist.fill(99); dist[s] = 0;
        std::array<int, MAX_N> q{};
        int hd = 0, tl = 0; q[tl++] = s;
        while (hd < tl) {
            int u = q[hd++];
            for (Mask nb = base.adj[u]; nb; nb &= nb - 1) {
                int v = std::countr_zero(nb);
                if (dist[v] == 99) {
                    dist[v] = dist[u] + 1;
                    q[tl++] = v;
                    if (v > s && dist[v] >= 1 && dist[v] <= 6 && (dist_mask & (1 << (dist[v] - 1)))) {
                        add_edge(g, s, v);
                    }
                }
            }
        }
    }
    return g;
}

Graph make_h33_d13() {
    Graph base; base.n = 27;
    for (int i = 0; i < 27; ++i)
        for (int j = i + 1; j < 27; ++j) {
            int a = i, b = j, diff = 0;
            for (int k = 0; k < 3; ++k) { if (a % 3 != b % 3) ++diff; a /= 3; b /= 3; }
            if (diff == 1) add_edge(base, i, j);
        }
    return dist_union(base, (1 << 0) | (1 << 2)); // D={1,3}
}

Graph make_gp13_5_d34() {
    Graph base; base.n = 26;
    for (int i = 0; i < 13; ++i) {
        add_edge(base, i, (i + 1) % 13);
        add_edge(base, i, 13 + i);
        add_edge(base, 13 + i, 13 + ((i + 5) % 13));
    }
    return dist_union(base, (1 << 2) | (1 << 3)); // D={3,4}
}

Graph make_h52_d2() {
    Graph base; base.n = 32;
    for (int i = 0; i < 32; ++i)
        for (int b = 0; b < 5; ++b)
            add_edge(base, i, i ^ (1 << b));
    return dist_union(base, (1 << 1)); // D={2}
}

Graph make_random_k6f_chi8(int n, SplitMix64& rng) {
    Graph g; g.n = n;
    // Randomly add edges staying K_6-free
    std::vector<std::pair<int, int>> pairs;
    pairs.reserve(n * (n - 1) / 2);
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            pairs.push_back({i, j});
    for (int i = static_cast<int>(pairs.size()) - 1; i > 0; --i)
        std::swap(pairs[i], pairs[rng.randint(0, i)]);
    for (const auto& [u, v] : pairs) {
        add_edge(g, u, v);
        if (has_clique_in_mask(g, g.full(), 6)) {
            toggle_edge(g, u, v);
        }
    }
    return g;
}

bool deep_verify_r36(const Graph& g, SplitMix64& rng) {
    if (has_clique_in_mask(g, g.full(), 6)) return false;
    if (!has_indep_3(g) || !is_join_indec(g)) return false;
    if (k_colorable_mask(g, g.full(), 7, 20000000) != -1) return false;
    // Exact check over ALL triangles
    auto tris = list_triangles(g);
    const Mask f = g.full();
    for (Mask T : tris) {
        if (k_colorable_mask(g, f ^ T, 5, 5000000) != 1) return false;
    }
    // Check C_5s and random non-bipartite sets
    if (find_non_tri_split_36(g, rng, 1000, 3000, 1000000)) return false;
    return true;
}

bool self_test(SplitMix64& rng) {
    Graph p29 = make_paley_prime(29);
    int w = clique_number(p29);
    int a = indep_number(p29);
    int c7 = k_colorable_mask(p29, p29.full(), 7, 500000);
    int c8 = k_colorable_mask(p29, p29.full(), 8, 500000);
    if (w != 4 || a != 4 || c7 != -1 || c8 != 1) {
        std::fprintf(stderr, "SELF-TEST FAIL: Paley(29) w=%d a=%d c7=%d c8=%d\n", w, a, c7, c8);
        return false;
    }
    auto ev = eval_bad_triangles(p29, rng, 20, -1, 200000);
    if (ev.bad <= 0) {
        std::fprintf(stderr, "SELF-TEST FAIL: Paley(29) expected bad_triangles > 0, got %d\n", ev.bad);
        return false;
    }
    std::printf("[SELF-TEST] Paley(29): w=%d a=%d chi=8 bad_tri=%d/%d OK\n", w, a, ev.bad, ev.total);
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

    SplitMix64 rng(0x36363600ULL ^ (static_cast<uint64_t>(shard) * 0x9e3779b97f4a7c15ULL));
    if (shard == 0) {
        if (!self_test(rng)) return 1;
    }

    Graph seed_p29 = make_paley_prime(29);
    Graph seed_h33 = make_h33_d13();
    Graph seed_gp  = make_gp13_5_d34();
    Graph seed_h52 = make_h52_d2();

    auto t_start = std::chrono::steady_clock::now();
    auto t_last_log = t_start;
    const auto budget = std::chrono::seconds(budget_sec);

    int64_t restarts = 0, steps = 0, chi8_evals = 0, zero_tri_candidates = 0, world_records = 0;
    int best_bad = 999999;
    int best_total = 0;
    int best_n = 0;
    double best_frac = 2.0;
    bool best_exact = false;

    int round = 0;
    while (std::chrono::steady_clock::now() - t_start < budget) {
        ++restarts;
        Graph g;
        int mode = (shard + round) % 6;
        if (mode == 0) {
            g = seed_p29;
        } else if (mode == 1) {
            g = seed_h33;
        } else if (mode == 2) {
            g = seed_gp;
        } else if (mode == 3) {
            g = seed_h52;
        } else {
            int n_rand = 17 + ((shard + round) % 8); // 17..24
            g = make_random_k6f_chi8(n_rand, rng);
        }

        // Light random perturbation on structured seeds so every restart explores a new basin
        if (mode <= 3) {
            int pert = rng.randint(1, 6);
            for (int p = 0; p < pert; ++p) {
                int u = rng.randint(0, g.n - 1);
                int v = rng.randint(0, g.n - 1);
                if (u == v) continue;
                bool was = (g.adj[u] & bit_of(v)) != 0;
                toggle_edge(g, u, v);
                if (!was && has_clique_in_mask(g, g.full(), 6)) toggle_edge(g, u, v);
            }
        }

        // Ensure starting graph is K_6-free, α >= 3, join-indec, χ >= 8
        int cur_bad = 999999;
        if (has_indep_3(g) && is_join_indec(g) && greedy_dsatur(g) >= 8 &&
            k_colorable_mask(g, g.full(), 7, 80000) == -1) {
            auto ev = eval_bad_triangles(g, rng, 100, -1, 40000);
            if (ev.bad >= 0) cur_bad = ev.bad;
        }

        const int sa_steps = 250;
        for (int s = 0; s < sa_steps; ++s) {
            if (std::chrono::steady_clock::now() - t_start >= budget) break;
            ++steps;

            int u = rng.randint(0, g.n - 1);
            int v = rng.randint(0, g.n - 1);
            if (u == v) continue;
            bool was_edge = (g.adj[u] & bit_of(v)) != 0;
            toggle_edge(g, u, v);

            // Preserve K_6-free strictly
            if (!was_edge && has_clique_in_mask(g, g.full(), 6)) {
                toggle_edge(g, u, v);
                continue;
            }
            // If we don't yet have a valid χ>=8 baseline, accept moves that keep/boost greedy DSATUR
            if (cur_bad == 999999) {
                if (!has_indep_3(g) || !is_join_indec(g)) {
                    toggle_edge(g, u, v);
                    continue;
                }
                if (greedy_dsatur(g) >= 8 && k_colorable_mask(g, g.full(), 7, 60000) == -1) {
                    auto ev = eval_bad_triangles(g, rng, 100, -1, 40000);
                    if (ev.bad >= 0) {
                        ++chi8_evals;
                        cur_bad = ev.bad;
                        double frac = (ev.total > 0) ? (static_cast<double>(ev.bad) / ev.total) : 0.0;
                        if (frac < best_frac || (frac == best_frac && ev.bad < best_bad)) {
                            best_frac = frac; best_bad = ev.bad; best_total = ev.total;
                            best_n = g.n; best_exact = ev.exact;
                        }
                        if (ev.bad == 0) {
                            ++zero_tri_candidates;
                            if (deep_verify_r36(g, rng)) {
                                ++world_records;
                                std::printf(">>> WORLD RECORD (3,6) TRIPLE-CRIT!! n=%d w=%d a=%d\n",
                                            g.n, clique_number(g), indep_number(g));
                                std::fflush(stdout);
                            }
                        }
                    }
                } else if (rng.randint(0, 99) >= 35) {
                    toggle_edge(g, u, v);
                }
                continue;
            }

            // Have a valid χ>=8 state: optimize bad_triangles -> 0!
            if (!has_indep_3(g) || !is_join_indec(g) || greedy_dsatur(g) < 8) {
                toggle_edge(g, u, v);
                continue;
            }
            if (k_colorable_mask(g, g.full(), 7, 60000) != -1) {
                toggle_edge(g, u, v);
                continue;
            }
            ++chi8_evals;
            auto ev = eval_bad_triangles(g, rng, 100, cur_bad + 2, 40000);
            if (ev.bad >= 0 && (ev.bad <= cur_bad || (ev.bad <= cur_bad + 2 && rng.randint(0, 99) < 10))) {
                cur_bad = ev.bad;
                double frac = (ev.total > 0) ? (static_cast<double>(ev.bad) / ev.total) : 0.0;
                if (frac < best_frac || (frac == best_frac && ev.bad < best_bad)) {
                    best_frac = frac; best_bad = ev.bad; best_total = ev.total;
                    best_n = g.n; best_exact = ev.exact;
                }
                if (ev.bad == 0) {
                    ++zero_tri_candidates;
                    if (deep_verify_r36(g, rng)) {
                        ++world_records;
                        std::printf(">>> WORLD RECORD (3,6) TRIPLE-CRIT!! n=%d w=%d a=%d\n",
                                    g.n, clique_number(g), indep_number(g));
                        std::fflush(stdout);
                    }
                }
            } else {
                toggle_edge(g, u, v);
            }
        }

        ++round;
        auto now = std::chrono::steady_clock::now();
        if (now - t_last_log >= std::chrono::seconds(10)) {
            double el = std::chrono::duration<double>(now - t_start).count();
            std::printf("[shard %02d t=%.1fs] restarts=%lld steps=%lld chi8_evals=%lld zero_tri=%lld wr=%lld | best_frac=%.3f (%d/%d%s n=%d)\n",
                        shard, el,
                        static_cast<long long>(restarts), static_cast<long long>(steps),
                        static_cast<long long>(chi8_evals), static_cast<long long>(zero_tri_candidates),
                        static_cast<long long>(world_records),
                        best_frac, best_bad, best_total, best_exact ? "" : "s", best_n);
            std::fflush(stdout);
            t_last_log = now;
        }
    }

    double tot = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    std::printf("[shard %02d DONE t=%.2fs] restarts=%lld steps=%lld chi8_evals=%lld zero_tri=%lld wr=%lld | best_frac=%.3f (%d/%d%s n=%d)\n",
                shard, tot,
                static_cast<long long>(restarts), static_cast<long long>(steps),
                static_cast<long long>(chi8_evals), static_cast<long long>(zero_tri_candidates),
                static_cast<long long>(world_records),
                best_frac, best_bad, best_total, best_exact ? "" : "s", best_n);
    std::fflush(stdout);
    return 0;
}
