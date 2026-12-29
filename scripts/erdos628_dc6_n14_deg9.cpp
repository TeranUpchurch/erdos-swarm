// erdos628_dc6_n14_deg9.cpp — 100% EXHAUSTIVE solver for k=6 non-apex double-critical
// graphs on n = 14 with δ(G) = 9 (deg(0) = 9, |R| = 4, δ(H) >= 4).
//
// Also runs an exact self-test proving n = 13, deg(0) = 9 has 0 valid H seeds (δ(H) >= 5)!
//
// Key exact pruning for n = 14, δ(G) = 9:
//   - H = G[N(0)] is a 9-vertex 3-colorable K_4-free graph with δ(H) >= 4 and no_nbr_subset_H.
//   - Partition sizes of H are in {(4,4,1), (4,3,2), (3,3,3)} (since (5,*,*) forces δ<=4 & no_nbr_subset fails).
//   - Every vertex u ∈ V(H) with deg_H(u) == 4 MUST be adjacent to ALL 4 vertices of R = V \ N[0]!
//     (Since deg_G(u) = 1 + deg_H(u) + deg_R(u) >= 9 => deg_R(u) >= 4 = |R|!)
//   - Every vertex u ∈ V(H) with deg_H(u) == 5 MUST be adjacent to >= 3 vertices of R.
//   - Therefore any H whose forced set F = {u : deg_H(u) == 4} contains a K_3 is DEAD whenever R has an edge
//     (actually wait: if F has a K_3, ANY edge b1~b2 in R creates a K_5 with that K_3! By antiRank, R has an edge!).
//
// CLI: ./erdos628_dc6_n14_deg9 <shard 0..19>
// Compile: g++ -O3 -std=c++20 -march=native -Wall -Wextra -Wshadow erdos628_dc6_n14_deg9.cpp -o erdos628_dc6_n14_deg9

#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <tuple>
#include <utility>
#include <vector>

namespace {

using Mask = uint32_t;
constexpr int MAX_N = 16;
inline Mask bit_of(int i) { return Mask(1) << i; }

struct Graph {
    int n = 0;
    std::array<Mask, MAX_N> adj{};
    Mask full() const { return (Mask(1) << n) - 1; }
    int deg(int v) const { return std::popcount(adj[v]); }
};

inline void add_edge(Graph& g, int u, int v) {
    g.adj[u] |= bit_of(v);
    g.adj[v] |= bit_of(u);
}

bool has_clique_mask(const Graph& g, Mask cand, int need) {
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
        if (has_clique_mask(g, cand & g.adj[v], need - 1)) return true;
    }
    return false;
}

bool is_k_col(const Graph& g, Mask subset, int k) {
    if (std::popcount(subset) <= k) return true;
    std::array<uint32_t, MAX_N> sat{};
    const uint32_t all_c = (uint32_t(1) << k) - 1;
    Mask uncol = subset;
    int v0 = -1, d0 = -1;
    for (Mask t = uncol; t; t &= t - 1) {
        int v = std::countr_zero(t);
        int d = std::popcount(g.adj[v] & subset);
        if (d > d0) { d0 = d; v0 = v; }
    }
    uncol &= ~bit_of(v0);
    for (Mask nb = g.adj[v0] & uncol; nb; nb &= nb - 1) sat[std::countr_zero(nb)] |= 1u;
    auto dfs = [&](auto&& self, int mu) -> bool {
        if (uncol == 0) return true;
        int bv = -1, bs = -1, bd = -1;
        for (Mask t = uncol; t; t &= t - 1) {
            int v = std::countr_zero(t);
            int s = std::popcount(sat[v]);
            if (s == k) return false;
            int d = std::popcount(g.adj[v] & uncol);
            if (s > bs || (s == bs && d > bd)) { bs = s; bd = d; bv = v; }
        }
        int lim = std::min(k - 1, mu + 1);
        uint32_t tm = (all_c ^ sat[bv]) & ((uint32_t(1) << (lim + 1)) - 1);
        uncol &= ~bit_of(bv);
        std::array<int, MAX_N> ch{};
        while (tm) {
            int c = std::countr_zero(tm);
            tm &= tm - 1;
            uint32_t bit = uint32_t(1) << c;
            int cn = 0;
            for (Mask nb = g.adj[bv] & uncol; nb; nb &= nb - 1) {
                int u = std::countr_zero(nb);
                if (!(sat[u] & bit)) { sat[u] |= bit; ch[cn++] = u; }
            }
            if (self(self, std::max(mu, c))) return true;
            for (int i = 0; i < cn; ++i) sat[ch[i]] ^= bit;
        }
        uncol |= bit_of(bv);
        return false;
    };
    return dfs(dfs, 0);
}

bool no_nbr_subset_H(const Graph& H) {
    for (int x = 0; x < H.n; ++x) {
        Mask nx = H.adj[x];
        for (int y = 0; y < H.n; ++y) {
            if (x == y || (nx & bit_of(y))) continue;
            if ((nx & ~H.adj[y]) == 0) return false;
        }
    }
    return true;
}

bool check_all_dc6_n14_d9(const Graph& g) {
    const Mask f = g.full();
    if (has_clique_mask(g, f, 5)) return false;
    for (int u = 0; u < g.n; ++u) if (g.deg(u) < 9) return false;
    for (int u = 0; u < g.n; ++u) if (!is_k_col(g, g.adj[u], 3)) return false;
    for (int u = 0; u < g.n; ++u) {
        for (Mask m = g.adj[u] & ~((Mask(1) << (u + 1)) - 1); m; m &= m - 1) {
            int v = std::countr_zero(m);
            if (std::popcount(g.adj[u] & g.adj[v]) < 4) return false;
        }
    }
    for (int u = 0; u < g.n; ++u) {
        Mask nu = g.adj[u];
        for (Mask mx = nu; mx; mx &= mx - 1) {
            int x = std::countr_zero(mx);
            Mask non_nb = nu & ~g.adj[x] & ~bit_of(x);
            Mask common = nu & g.adj[x];
            for (Mask my = non_nb; my; my &= my - 1) {
                int y = std::countr_zero(my);
                if ((common & ~g.adj[y]) == 0) return false;
            }
        }
    }
    if (is_k_col(g, f, 5)) return false;
    if (!is_k_col(g, f, 6)) return false;
    for (int u = 0; u < g.n; ++u) {
        for (Mask m = g.adj[u] & ~((Mask(1) << (u + 1)) - 1); m; m &= m - 1) {
            int v = std::countr_zero(m);
            if (!is_k_col(g, f ^ bit_of(u) ^ bit_of(v), 4)) return false;
        }
    }
    return true;
}

std::vector<int> build_canon_r_graphs(int R_sz, std::vector<std::pair<int, int>>& r_pairs) {
    r_pairs.clear();
    for (int i = 0; i < R_sz; ++i)
        for (int j = i + 1; j < R_sz; ++j)
            r_pairs.push_back({i, j});
    const int n_edges = static_cast<int>(r_pairs.size());
    std::vector<bool> seen(1 << n_edges, false);
    std::vector<int> canon;
    for (int bm = 1; bm < (1 << n_edges); ++bm) {
        if (seen[bm]) continue;
        canon.push_back(bm);
        std::array<int, 4> p = {0, 1, 2, 3};
        do {
            int nbm = 0;
            for (int e = 0; e < n_edges; ++e) {
                if (!(bm & (1 << e))) continue;
                int a = p[r_pairs[e].first], b = p[r_pairs[e].second];
                if (a > b) std::swap(a, b);
                for (int e2 = 0; e2 < n_edges; ++e2)
                    if (r_pairs[e2].first == a && r_pairs[e2].second == b) { nbm |= (1 << e2); break; }
            }
            seen[nbm] = true;
        } while (std::next_permutation(p.begin(), p.begin() + R_sz));
    }
    return canon;
}

struct Stats {
    int64_t h_total = 0;
    int64_t h_forced_k3_pruned = 0;
    int64_t h_tested = 0;
    int64_t full_checked = 0;
    int64_t dc_hits = 0;
};

// Solve all |R|=4 extensions for a single valid 9-vertex H seed!
void solve_one_H(const Graph& H, const std::vector<int>& canon_r,
                 const std::vector<std::pair<int, int>>& r_pairs, Stats& st) {
    // Forced mask F: every u with deg_H(u) == 4 MUST be adjacent to ALL 4 vertices of R!
    Mask forced = 0;
    std::array<int, 9> need_R{};
    for (int u = 0; u < 9; ++u) {
        need_R[u] = std::max(0, 8 - H.deg(u));
        if (need_R[u] == 4) forced |= bit_of(u);
    }
    // By antiRank, R contains at least one edge b_i ~ b_j.
    // So if H[forced] contains a triangle K_3, then {b_i, b_j} ∪ K_3 is a K_5 -> IMPOSSIBLE!
    if (has_clique_mask(H, forced, 3)) {
        ++st.h_forced_k3_pruned;
        return;
    }
    ++st.h_tested;

    // Build valid masks m ⊆ {0..8} such that:
    //   - forced ⊆ m
    //   - |m| >= 6 (since deg_R(b) <= 3 and deg_G(b) >= 9 => |m| >= 6)
    //   - H[m] is K_4-free
    //   - no_nbr_subset(u, 0, b): for every u in m, ¬(N_H(u) ⊆ m)
    Mask free_bits = ((Mask(1) << 9) - 1) ^ forced;
    std::vector<int> free_list;
    for (Mask t = free_bits; t; t &= t - 1) free_list.push_back(std::countr_zero(t));
    int nf = static_cast<int>(free_list.size());
    std::vector<Mask> masks;
    for (int fm = 0; fm < (1 << nf); ++fm) {
        Mask m = forced;
        for (int i = 0; i < nf; ++i) if (fm & (1 << i)) m |= bit_of(free_list[i]);
        if (std::popcount(m) < 6) continue;
        if (has_clique_mask(H, m, 4)) continue;
        bool ok = true;
        for (Mask t = m; t; t &= t - 1) {
            int u = std::countr_zero(t);
            if ((H.adj[u] & ~m) == 0) { ok = false; break; }
        }
        if (ok) masks.push_back(m);
    }
    if (masks.empty()) return;

    const int n_edges = static_cast<int>(r_pairs.size());
    for (int bm : canon_r) {
        std::array<Mask, 4> r_adj{};
        std::array<int, 4> r_deg{};
        for (int e = 0; e < n_edges; ++e) {
            if (bm & (1 << e)) {
                int i = r_pairs[e].first, j = r_pairs[e].second;
                r_adj[i] |= bit_of(j);
                r_adj[j] |= bit_of(i);
            }
        }
        for (int i = 0; i < 4; ++i) r_deg[i] = std::popcount(r_adj[i]);

        std::array<std::vector<Mask>, 4> cand;
        bool possible = true;
        for (int i = 0; i < 4; ++i) {
            int req = 9 - r_deg[i];
            for (Mask m : masks) {
                if (std::popcount(m) >= req) cand[i].push_back(m);
            }
            if (cand[i].empty()) { possible = false; break; }
        }
        if (!possible) continue;

        std::array<Mask, 4> chosen{};
        std::array<int, 9> cur_R{};
        auto bt = [&](auto&& self, int i) -> void {
            if (i == 4) {
                for (int u = 0; u < 9; ++u) if (cur_R[u] < need_R[u]) return;
                Graph G; G.n = 14;
                for (int u = 0; u < 9; ++u) {
                    add_edge(G, 0, 1 + u);
                    for (Mask m = H.adj[u]; m; m &= m - 1) {
                        int v = std::countr_zero(m);
                        if (v > u) add_edge(G, 1 + u, 1 + v);
                    }
                }
                for (int a = 0; a < 4; ++a) {
                    for (Mask m = chosen[a]; m; m &= m - 1) add_edge(G, 10 + a, 1 + std::countr_zero(m));
                    for (int b = a + 1; b < 4; ++b)
                        if (r_adj[a] & bit_of(b)) add_edge(G, 10 + a, 10 + b);
                }
                ++st.full_checked;
                if (check_all_dc6_n14_d9(G)) {
                    ++st.dc_hits;
                    std::printf(">>> WORLD RECORD DC(2,5) n=14 deg(0)=9!! bm=%d\n", bm);
                    for (int v = 0; v < 14; ++v) std::printf("  G[%2d]=0x%04x\n", v, G.adj[v]);
                    std::fflush(stdout);
                }
                return;
            }
            int rem = 4 - i;
            for (int u = 0; u < 9; ++u) if (cur_R[u] + rem < need_R[u]) return;
            for (Mask m : cand[i]) {
                bool ok = true;
                for (int j = 0; j < i; ++j) {
                    if (!(r_adj[i] & bit_of(j))) continue;
                    Mask inter = m & chosen[j];
                    if (has_clique_mask(H, inter, 3)) { ok = false; break; }
                    for (int k = 0; k < j; ++k) {
                        if ((r_adj[i] & bit_of(k)) && (r_adj[j] & bit_of(k))) {
                            if (has_clique_mask(H, inter & chosen[k], 2)) { ok = false; break; }
                        }
                    }
                    if (!ok) break;
                }
                if (!ok) continue;
                chosen[i] = m;
                for (Mask t = m; t; t &= t - 1) ++cur_R[std::countr_zero(t)];
                self(self, i + 1);
                for (Mask t = m; t; t &= t - 1) --cur_R[std::countr_zero(t)];
            }
        };
        bt(bt, 0);
    }
}

// Enumerate ALL 9-vertex K_{a,b,c} subgraphs H with δ(H) >= min_d, no_nbr_subset_H, K_4-free.
// Sharded by a callback index (counter % num_shards == shard) so ZERO memory overhead!
void enum_and_solve_part(int a, int b, int c, int min_d,
                         const std::vector<int>& canon_r,
                         const std::vector<std::pair<int, int>>& r_pairs,
                         int shard, int num_shards, Stats& st, bool solve_it) {
    std::vector<int> part;
    for (int i = 0; i < a; ++i) part.push_back(0);
    for (int i = 0; i < b; ++i) part.push_back(1);
    for (int i = 0; i < c; ++i) part.push_back(2);

    Graph base; base.n = 9;
    std::vector<std::pair<int, int>> edges;
    for (int i = 0; i < 9; ++i)
        for (int j = i + 1; j < 9; ++j)
            if (part[i] != part[j]) {
                add_edge(base, i, j);
                edges.push_back({i, j});
            }

    std::array<int, 9> cur_deg{};
    for (int i = 0; i < 9; ++i) cur_deg[i] = base.deg(i);
    const int E = static_cast<int>(edges.size());
    Graph H = base;

    // Shard by the first 6 edges of the deletion tree (2^6 = 64 >= 20, near-perfect balance!)
    auto dfs = [&](auto&& self, int ei, int split_bits) -> void {
        if (ei == 6 && (split_bits % num_shards != shard)) return;
        if (ei == E) {
            if (!no_nbr_subset_H(H)) return;
            if (has_clique_mask(H, H.full(), 4)) return;
            ++st.h_total;
            if (solve_it) solve_one_H(H, canon_r, r_pairs, st);
            return;
        }
        // Keep edge ei
        self(self, ei + 1, (ei < 6) ? (split_bits << 1) : split_bits);
        // Delete edge ei if both endpoints stay >= min_d
        auto [u, v] = edges[ei];
        if (cur_deg[u] - 1 >= min_d && cur_deg[v] - 1 >= min_d) {
            H.adj[u] ^= bit_of(v);
            H.adj[v] ^= bit_of(u);
            --cur_deg[u]; --cur_deg[v];
            self(self, ei + 1, (ei < 6) ? ((split_bits << 1) | 1) : split_bits);
            ++cur_deg[u]; ++cur_deg[v];
            H.adj[u] ^= bit_of(v);
            H.adj[v] ^= bit_of(u);
        }
    };
    dfs(dfs, 0, 0);
}

bool self_test_n13_d9() {
    std::vector<std::pair<int, int>> rp;
    std::vector<int> cr;
    Stats st{};
    for (auto [a, b, c] : std::vector<std::tuple<int,int,int>>{{4,4,1}, {4,3,2}, {3,3,3}}) {
        enum_and_solve_part(a, b, c, 5, cr, rp, 0, 1, st, false);
    }
    std::printf("[SELF-TEST] n=13 deg(0)=9 (δ(H)>=5) [EXHAUSTIVE]: h_total=%lld %s\n",
                static_cast<long long>(st.h_total), st.h_total == 0 ? "OK" : "FAIL");
    std::fflush(stdout);
    return st.h_total == 0;
}

} // namespace

int main(int argc, char** argv) {
    if (argc < 2) {
        std::fprintf(stderr, "Usage: %s <shard 0..19>\n", argv[0]);
        return 1;
    }
    int shard = std::atoi(argv[1]);
    if (shard < 0 || shard > 19) {
        std::fprintf(stderr, "Error: shard must be in 0..19\n");
        return 1;
    }
    if (shard == 0) {
        if (!self_test_n13_d9()) return 1;
    }

    auto t0 = std::chrono::steady_clock::now();
    std::vector<std::pair<int, int>> r_pairs;
    auto canon_r = build_canon_r_graphs(4, r_pairs);

    Stats st{};
    for (auto [a, b, c] : std::vector<std::tuple<int,int,int>>{{4,4,1}, {4,3,2}, {3,3,3}}) {
        Stats sub{};
        enum_and_solve_part(a, b, c, 4, canon_r, r_pairs, shard, 20, sub, true);
        std::printf("[shard %02d] (%d,%d,%d): h_total=%lld h_k3_pruned=%lld h_tested=%lld full=%lld dc=%lld\n",
                    shard, a, b, c,
                    static_cast<long long>(sub.h_total),
                    static_cast<long long>(sub.h_forced_k3_pruned),
                    static_cast<long long>(sub.h_tested),
                    static_cast<long long>(sub.full_checked),
                    static_cast<long long>(sub.dc_hits));
        std::fflush(stdout);
        st.h_total += sub.h_total;
        st.h_forced_k3_pruned += sub.h_forced_k3_pruned;
        st.h_tested += sub.h_tested;
        st.full_checked += sub.full_checked;
        st.dc_hits += sub.dc_hits;
    }

    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::printf("[shard %02d DONE t=%.2fs] h_total=%lld h_k3_pruned=%lld h_tested=%lld full_checked=%lld dc_hits=%lld\n",
                shard, sec,
                static_cast<long long>(st.h_total),
                static_cast<long long>(st.h_forced_k3_pruned),
                static_cast<long long>(st.h_tested),
                static_cast<long long>(st.full_checked),
                static_cast<long long>(st.dc_hits));
    std::fflush(stdout);
    return 0;
}
