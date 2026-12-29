// erdos628_dc6_n14_deg8.cpp — 100% EXHAUSTIVE solver for k=6 non-apex double-critical
// graphs on n = 14 with δ(G) = 8 (i.e. deg(0) = 8), using the ONLY TWO non-isomorphic
// neighborhood graphs H = G[N(0)] proved by Worker B:
//   I_0 = {0,1,2}, I_1 = {3,4,5}, I_2 = {6,7}
//   m = 1 (4-regular): K_{3,3,2} - [(0,3), (1,6), (2,7), (4,6), (5,7)]
//   m = 2 (4^6 5^2):   K_{3,3,2} - [(0,3), (1,4), (2,6), (5,7)]
//
// Shards work cleanly over 0..19 by partitioning (mode, B_graph, first_mask_idx).
// Self-test on shard 0 exhaustively verifies n = 13, deg(0) = 8 gives 0 hits!
//
// CLI: ./erdos628_dc6_n14_deg8 <shard 0..19>
// Compile: g++ -O3 -std=c++20 -march=native -Wall -Wextra -Wshadow erdos628_dc6_n14_deg8.cpp -o erdos628_dc6_n14_deg8

#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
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

Graph build_seed_H(int mode) {
    Graph H;
    H.n = 8;
    static constexpr int part[8] = {0, 0, 0, 1, 1, 1, 2, 2};
    for (int i = 0; i < 8; ++i)
        for (int j = i + 1; j < 8; ++j)
            if (part[i] != part[j]) add_edge(H, i, j);
    auto rem = [&](int u, int v) {
        H.adj[u] &= ~bit_of(v);
        H.adj[v] &= ~bit_of(u);
    };
    if (mode == 1) {
        rem(0, 3); rem(1, 6); rem(2, 7); rem(4, 6); rem(5, 7);
    } else {
        rem(0, 3); rem(1, 4); rem(2, 6); rem(5, 7);
    }
    return H;
}

bool check_all_dc6(const Graph& g) {
    const Mask f = g.full();
    if (has_clique_mask(g, f, 5)) return false;
    for (int u = 0; u < g.n; ++u) if (g.deg(u) < 8) return false;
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

std::vector<Mask> build_valid_masks_in_H(const Graph& H, int min_d) {
    std::vector<Mask> out;
    for (Mask m = 0; m < 256u; ++m) {
        if (std::popcount(m) < min_d) continue;
        if (has_clique_mask(H, m, 4)) continue;
        // Free no_nbr_subset(u, 0, b) filter: for every u in m, cannot have N_H(u) ⊆ m
        bool ok = true;
        for (Mask t = m; t; t &= t - 1) {
            int u = std::countr_zero(t);
            if ((H.adj[u] & ~m) == 0) { ok = false; break; }
        }
        if (ok) out.push_back(m);
    }
    return out;
}

std::vector<int> build_canon_b_graphs(int B_sz, std::vector<std::pair<int, int>>& b_pairs) {
    b_pairs.clear();
    for (int i = 0; i < B_sz; ++i)
        for (int j = i + 1; j < B_sz; ++j)
            b_pairs.push_back({i, j});
    const int n_b_edges = static_cast<int>(b_pairs.size());
    std::vector<bool> seen(1 << n_b_edges, false);
    std::vector<int> canon;
    for (int bm = 1; bm < (1 << n_b_edges); ++bm) {
        if (seen[bm]) continue;
        canon.push_back(bm);
        std::array<int, 5> p = {0, 1, 2, 3, 4};
        do {
            int nbm = 0;
            for (int e = 0; e < n_b_edges; ++e) {
                if (!(bm & (1 << e))) continue;
                int a = p[b_pairs[e].first];
                int b = p[b_pairs[e].second];
                if (a > b) std::swap(a, b);
                for (int e2 = 0; e2 < n_b_edges; ++e2) {
                    if (b_pairs[e2].first == a && b_pairs[e2].second == b) { nbm |= (1 << e2); break; }
                }
            }
            seen[nbm] = true;
        } while (std::next_permutation(p.begin(), p.begin() + B_sz));
    }
    return canon;
}

struct WorkStats {
    int64_t full_checked = 0;
    int64_t dc_hits = 0;
};

void solve_one_b_graph(int n, int mode, int bm, const std::vector<std::pair<int, int>>& b_pairs,
                       const Graph& H, const std::vector<Mask>& masks,
                       int shard, int num_shards, bool shard_by_first_mask, WorkStats& st) {
    const int B_sz = n - 9;
    const int n_b_edges = static_cast<int>(b_pairs.size());
    std::array<int, 8> need_B{};
    for (int u = 0; u < 8; ++u) need_B[u] = std::max(0, 7 - H.deg(u));

    std::array<Mask, 5> b_adj{};
    std::array<int, 5> b_deg{};
    for (int e = 0; e < n_b_edges; ++e) {
        if (bm & (1 << e)) {
            int i = b_pairs[e].first, j = b_pairs[e].second;
            b_adj[i] |= bit_of(j);
            b_adj[j] |= bit_of(i);
        }
    }
    for (int i = 0; i < B_sz; ++i) b_deg[i] = std::popcount(b_adj[i]);

    std::array<std::vector<Mask>, 5> cand;
    int sum_max = 0, sum_need = 0;
    for (int u = 0; u < 8; ++u) sum_need += need_B[u];
    for (int i = 0; i < B_sz; ++i) {
        int req = 8 - b_deg[i];
        int best_d = 0;
        for (Mask m : masks) {
            if (std::popcount(m) >= req) {
                cand[i].push_back(m);
                best_d = std::max(best_d, std::popcount(m));
            }
        }
        if (cand[i].empty()) return;
        sum_max += best_d;
    }
    if (sum_max < sum_need) return;

    std::array<Mask, 5> chosen{};
    std::array<int, 8> cur_deg_B{};

    auto bt = [&](auto&& self, int i) -> void {
        if (i == B_sz) {
            for (int u = 0; u < 8; ++u) if (cur_deg_B[u] < need_B[u]) return;
            Graph G; G.n = n;
            for (int u = 0; u < 8; ++u) {
                add_edge(G, 0, u + 1);
                for (Mask m = H.adj[u]; m; m &= m - 1) {
                    int v = std::countr_zero(m);
                    if (v > u) add_edge(G, u + 1, v + 1);
                }
            }
            for (int a = 0; a < B_sz; ++a) {
                for (Mask m = chosen[a]; m; m &= m - 1) add_edge(G, 9 + a, 1 + std::countr_zero(m));
                for (int b = a + 1; b < B_sz; ++b) {
                    if (b_adj[a] & bit_of(b)) add_edge(G, 9 + a, 9 + b);
                }
            }
            // no_nbr_subset(u, b, 0): for each u ~ b, N_B(u) ∩ N_B(b) != ∅
            for (int a = 0; a < B_sz; ++a) {
                for (Mask m = chosen[a]; m; m &= m - 1) {
                    int u = std::countr_zero(m);
                    Mask common_b = G.adj[9 + a] & G.adj[1 + u] & ~((Mask(1) << 9) - 1);
                    if (common_b == 0) return;
                }
            }
            ++st.full_checked;
            if (check_all_dc6(G)) {
                ++st.dc_hits;
                std::printf(">>> WORLD RECORD DC(2,5)!! n=%d mode=%d bm=%d\n", n, mode, bm);
                for (int v = 0; v < n; ++v) std::printf("  G[%2d]=0x%04x\n", v, G.adj[v]);
                std::fflush(stdout);
            }
            return;
        }
        int rem_v = B_sz - i;
        for (int u = 0; u < 8; ++u) if (cur_deg_B[u] + rem_v < need_B[u]) return;

        const auto& cl = cand[i];
        size_t n_cl = cl.size();
        for (size_t ci = 0; ci < n_cl; ++ci) {
            if (i == 0 && shard_by_first_mask && (static_cast<int>(ci) % num_shards != shard)) continue;
            Mask m = cl[ci];
            bool ok = true;
            for (int j = 0; j < i; ++j) {
                if (!(b_adj[i] & bit_of(j))) continue;
                Mask inter = m & chosen[j];
                if (has_clique_mask(H, inter, 3)) { ok = false; break; }
                for (int k = 0; k < j; ++k) {
                    if ((b_adj[i] & bit_of(k)) && (b_adj[j] & bit_of(k))) {
                        if (has_clique_mask(H, inter & chosen[k], 2)) { ok = false; break; }
                    }
                }
                if (!ok) break;
            }
            if (!ok) continue;
            chosen[i] = m;
            for (Mask t = m; t; t &= t - 1) ++cur_deg_B[std::countr_zero(t)];
            self(self, i + 1);
            for (Mask t = m; t; t &= t - 1) --cur_deg_B[std::countr_zero(t)];
        }
    };
    bt(bt, 0);
}

bool self_test_n13() {
    std::vector<std::pair<int, int>> bp;
    auto canon = build_canon_b_graphs(4, bp);
    WorkStats st{};
    for (int mode : {1, 2}) {
        Graph H = build_seed_H(mode);
        auto masks = build_valid_masks_in_H(H, 5);
        for (int bm : canon) {
            solve_one_b_graph(13, mode, bm, bp, H, masks, 0, 1, false, st);
        }
    }
    std::printf("[SELF-TEST] n=13 deg(0)=8 [EXHAUSTIVE]: full_checked=%lld dc_hits=%lld %s\n",
                static_cast<long long>(st.full_checked), static_cast<long long>(st.dc_hits),
                st.dc_hits == 0 ? "OK" : "FAIL");
    std::fflush(stdout);
    return st.dc_hits == 0;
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
    constexpr int NUM_SHARDS = 20;

    if (shard == 0) {
        if (!self_test_n13()) return 1;
    }

    auto t0 = std::chrono::steady_clock::now();
    std::vector<std::pair<int, int>> bp;
    auto canon = build_canon_b_graphs(5, bp); // 33 non-empty non-isomorphic B graphs on 5 vertices

    WorkStats st{};
    int tasks_done = 0;
    for (int mode : {1, 2}) {
        Graph H = build_seed_H(mode);
        auto masks = build_valid_masks_in_H(H, 4);
        for (size_t bi = 0; bi < canon.size(); ++bi) {
            int bm = canon[bi];
            // Shard EVERY (mode, bm) by first_mask_idx so even the slowest sparse B-graphs
            // (with 1-2 edges) are perfectly balanced across all 20 runners!
            solve_one_b_graph(14, mode, bm, bp, H, masks, shard, NUM_SHARDS, true, st);
            ++tasks_done;
        }
    }

    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::printf("[shard %02d DONE t=%.2fs] (mode,bm)=%d/66 full_checked=%lld dc_hits=%lld\n",
                shard, sec, tasks_done,
                static_cast<long long>(st.full_checked), static_cast<long long>(st.dc_hits));
    std::fflush(stdout);
    return 0;
}
