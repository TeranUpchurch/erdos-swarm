// erdos628_dc6_n15_deg8.cpp — 100% EXHAUSTIVE solver for k=6 non-apex double-critical
// graphs on n = 15 with δ(G) = 8 (deg(0) = 8, |B| = 6).
//
// Sound reductions (all proved in Lean 4 in work/628/Erdos628_k6_delta8.lean):
//   1. ONLY 2 non-isomorphic H = G[N(0)] graphs (m=1: 4-regular, m=2: 4^6 5^2):
//        I_0 = {0,1,2}, I_1 = {3,4,5}, I_2 = {6,7}
//        m = 1: K_{3,3,2} - [(0,3), (1,6), (2,7), (4,6), (5,7)]
//        m = 2: K_{3,3,2} - [(0,3), (1,4), (2,6), (5,7)]
//   2. Every edge of B = G[V \ N[0]] lies in a triangle inside B (by nns(b1, b2, 0));
//      since deg(0)=8=δ(G) and N_H(b) != H (by nns(0, u, b)), δ(B) >= 2 and K_5-free:
//      reduces 155 non-empty 6-vertex graphs to ONLY 28!
//   3. Strict valid masks m ⊆ H: |m| >= 3, K_4-free, ∀ u ∈ H, N_H(u) ⊄ m (by nns(0, u, b)):
//      148 masks (m=1) and 159 masks (m=2).
//   4. Incremental |N(b_i) ∩ N(b_j)| >= 4, |N(u) ∩ N(b_i)| >= 4, K_5-free, forced masks,
//      exact twin symmetry breaking in B, and exact 3-colorability of every neighborhood.
//
// Usage: ./erdos628_dc6_n15_deg8 <shard 0..num_shards-1> [num_shards=20] [max_sec=0]
// Compile: g++ -O3 -std=c++20 -march=native -Wall -Wextra -Wshadow scripts/erdos628_dc6_n15_deg8.cpp -o erdos628_dc6_n15_deg8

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
    if (mode == 1) { rem(0, 3); rem(1, 6); rem(2, 7); rem(4, 6); rem(5, 7); }
    else           { rem(0, 3); rem(1, 4); rem(2, 6); rem(5, 7); }
    return H;
}

bool check_all_dc6(const Graph& g) {
    const Mask f = g.full();
    if (has_clique_mask(g, f, 5)) return false;
    for (int u = 0; u < g.n; ++u)
        if (g.deg(u) < 8) return false;
    for (int u = 0; u < g.n; ++u)
        if (!is_k_col(g, g.adj[u], 3)) return false;
    for (int u = 0; u < g.n; ++u)
        for (Mask m = g.adj[u] & ~((Mask(1) << (u + 1)) - 1); m; m &= m - 1)
            if (std::popcount(g.adj[u] & g.adj[std::countr_zero(m)]) < 4) return false;
    for (int u = 0; u < g.n; ++u) {
        Mask nu = g.adj[u];
        for (Mask mx = nu; mx; mx &= mx - 1) {
            int x = std::countr_zero(mx);
            Mask common = nu & g.adj[x];
            for (int y = 0; y < g.n; ++y)
                if (y != u && y != x && (common & ~g.adj[y]) == 0) return false;
        }
    }
    if (is_k_col(g, f, 5)) return false;
    if (!is_k_col(g, f, 6)) return false;
    for (int u = 0; u < g.n; ++u)
        for (Mask m = g.adj[u] & ~((Mask(1) << (u + 1)) - 1); m; m &= m - 1)
            if (!is_k_col(g, f ^ bit_of(u) ^ bit_of(std::countr_zero(m)), 4)) return false;
    return true;
}

std::vector<int> build_canon_b6_tri(std::vector<std::pair<int, int>>& bp) {
    bp.clear();
    std::array<std::array<int, 6>, 6> eidx{};
    for (int i = 0; i < 6; ++i)
        for (int j = i + 1; j < 6; ++j) {
            eidx[i][j] = eidx[j][i] = static_cast<int>(bp.size());
            bp.push_back({i, j});
        }
    const int E = 15;
    std::vector<bool> seen(1 << E, false);
    std::vector<int> canon;
    std::vector<std::array<int, 6>> perms;
    std::array<int, 6> p = {0, 1, 2, 3, 4, 5};
    do { perms.push_back(p); } while (std::next_permutation(p.begin(), p.end()));

    for (int bm = 1; bm < (1 << E); ++bm) {
        if (seen[bm]) continue;
        for (auto& q : perms) {
            int nbm = 0;
            for (int e = 0; e < E; ++e)
                if (bm & (1 << e)) nbm |= (1 << eidx[q[bp[e].first]][q[bp[e].second]]);
            seen[nbm] = true;
        }
        std::array<Mask, 6> adj{};
        for (int e = 0; e < E; ++e)
            if (bm & (1 << e)) {
                adj[bp[e].first] |= bit_of(bp[e].second);
                adj[bp[e].second] |= bit_of(bp[e].first);
            }
        bool ok = true;
        for (int i = 0; i < 6; ++i) {
            if (std::popcount(adj[i]) < 2) { ok = false; break; }
            for (Mask m = adj[i]; m; m &= m - 1) {
                int j = std::countr_zero(m);
                if (j > i && (adj[i] & adj[j]) == 0) { ok = false; break; }
            }
            if (!ok) break;
        }
        if (!ok) continue;
        bool k5 = false;
        for (int skip = 0; skip < 6; ++skip) {
            bool all4 = true;
            for (int i = 0; i < 6; ++i)
                if (i != skip && std::popcount(adj[i] & ~bit_of(skip)) != 4) {
                    all4 = false;
                    break;
                }
            if (all4) { k5 = true; break; }
        }
        if (!k5) canon.push_back(bm);
    }
    return canon;
}

struct WorkStats {
    int64_t nodes = 0;
    int64_t full_checked = 0;
    int64_t dc_hits = 0;
    bool timed_out = false;
};

void solve_one_b6(int mode, int bm, const std::vector<std::pair<int, int>>& bp,
                  const Graph& H, const std::vector<Mask>& masks,
                  const std::array<int, 8>& need_B, int sum_need,
                  int shard, int num_shards, WorkStats& st,
                  std::chrono::steady_clock::time_point t0, int max_sec) {
    std::array<Mask, 6> b_adj{};
    std::array<int, 6> b_deg{};
    for (int e = 0; e < 15; ++e)
        if (bm & (1 << e)) {
            int x = bp[e].first, y = bp[e].second;
            b_adj[x] |= bit_of(y);
            b_adj[y] |= bit_of(x);
        }
    for (int i = 0; i < 6; ++i) b_deg[i] = std::popcount(b_adj[i]);

    std::array<std::vector<Mask>, 6> cand;
    int sum_max = 0;
    for (int i = 0; i < 6; ++i) {
        int req = 8 - b_deg[i], max_m = 0;
        for (Mask m : masks)
            if (std::popcount(m) >= req) {
                cand[i].push_back(m);
                max_m = std::max(max_m, std::popcount(m));
            }
        if (cand[i].empty()) return;
        sum_max += max_m;
    }
    if (sum_max < sum_need) return;

    std::array<int, 6> ord = {0, 1, 2, 3, 4, 5};
    std::sort(ord.begin(), ord.end(), [&](int a, int b) {
        if (cand[a].size() != cand[b].size()) return cand[a].size() < cand[b].size();
        return b_deg[a] > b_deg[b];
    });
    std::array<Mask, 6> nb_adj{};
    std::array<std::vector<Mask>, 6> ncand;
    std::array<std::array<int, 6>, 6> nb_comm{};
    for (int i = 0; i < 6; ++i) {
        ncand[i] = std::move(cand[ord[i]]);
        for (int j = 0; j < 6; ++j)
            if (b_adj[ord[i]] & bit_of(ord[j])) nb_adj[i] |= bit_of(j);
    }
    for (int i = 0; i < 6; ++i)
        for (int j = 0; j < 6; ++j)
            nb_comm[i][j] = std::popcount(nb_adj[i] & nb_adj[j]);

    std::array<int, 6> twin_prev{};
    twin_prev.fill(-1);
    for (int j = 1; j < 6; ++j) {
        for (int i = j - 1; i >= 0; --i) {
            Mask mi = nb_adj[i] & ~(bit_of(i) | bit_of(j));
            Mask mj = nb_adj[j] & ~(bit_of(i) | bit_of(j));
            if (mi == mj) { twin_prev[j] = i; break; }
        }
    }

    std::array<Mask, 6> chosen{};
    std::array<int, 8> cur_B{};
    auto bt = [&](auto&& self, int i) -> void {
        if (st.timed_out) return;
        if ((++st.nodes & 0x3FFFF) == 0 && max_sec > 0) {
            if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() >= max_sec) {
                st.timed_out = true;
                return;
            }
        }
        if (i == 6) {
            for (int u = 0; u < 8; ++u)
                if (cur_B[u] < need_B[u]) return;
            Graph G;
            G.n = 15;
            for (int u = 0; u < 8; ++u) {
                add_edge(G, 0, 1 + u);
                for (Mask m = H.adj[u]; m; m &= m - 1) {
                    int v = std::countr_zero(m);
                    if (v > u) add_edge(G, 1 + u, 1 + v);
                }
            }
            for (int a = 0; a < 6; ++a) {
                for (Mask m = chosen[a]; m; m &= m - 1)
                    add_edge(G, 9 + a, 1 + std::countr_zero(m));
                for (int b = a + 1; b < 6; ++b)
                    if (nb_adj[a] & bit_of(b)) add_edge(G, 9 + a, 9 + b);
            }
            for (int a = 0; a < 6; ++a) {
                if (!is_k_col(G, G.adj[9 + a], 3)) return;
                for (Mask m = chosen[a]; m; m &= m - 1)
                    if (std::popcount(G.adj[9 + a] & G.adj[1 + std::countr_zero(m)]) < 4)
                        return;
            }
            for (int u = 0; u < 8; ++u)
                if (!is_k_col(G, G.adj[1 + u], 3)) return;
            ++st.full_checked;
            if (check_all_dc6(G)) {
                ++st.dc_hits;
                std::printf(">>> WORLD RECORD DC(2,5) n=15 deg(0)=8!! mode=%d bm=%d\n", mode, bm);
                for (int v = 0; v < 15; ++v) std::printf("  G[%2d]=0x%04x\n", v, G.adj[v]);
                std::fflush(stdout);
            }
            return;
        }
        int rem = 6 - i;
        Mask forced = 0;
        for (int u = 0; u < 8; ++u) {
            if (cur_B[u] + rem < need_B[u]) return;
            if (cur_B[u] + rem == need_B[u]) forced |= bit_of(u);
        }
        int rem_in_ni = std::popcount(nb_adj[i] & ~((Mask(1) << (i + 1)) - 1));
        Mask min_m = (twin_prev[i] >= 0) ? chosen[twin_prev[i]] : 0u;
        const auto& cl = ncand[i];
        for (size_t ci = 0; ci < cl.size(); ++ci) {
            if (i == 0 && (static_cast<int>(ci) % num_shards != shard)) continue;
            Mask m = cl[ci];
            if (m < min_m) continue;
            if ((m & forced) != forced) continue;
            bool ok = true;
            for (int j = 0; j < i; ++j) {
                if (!(nb_adj[i] & bit_of(j))) continue;
                Mask inter = m & chosen[j];
                if (std::popcount(inter) + nb_comm[i][j] < 4) { ok = false; break; }
                if (has_clique_mask(H, inter, 3)) { ok = false; break; }
                for (int k = 0; k < j; ++k) {
                    if ((nb_adj[i] & bit_of(k)) && (nb_adj[j] & bit_of(k))) {
                        Mask inter3 = inter & chosen[k];
                        if (has_clique_mask(H, inter3, 2)) { ok = false; break; }
                        for (int l = 0; l < k; ++l)
                            if ((nb_adj[i] & bit_of(l)) && (nb_adj[j] & bit_of(l)) &&
                                (nb_adj[k] & bit_of(l)))
                                if ((inter3 & chosen[l]) != 0) { ok = false; break; }
                        if (!ok) break;
                    }
                }
                if (!ok) break;
            }
            if (!ok) continue;
            for (Mask t = m; t; t &= t - 1) {
                int u = std::countr_zero(t);
                int h_com = std::popcount(H.adj[u] & m);
                if (h_com >= 4) continue;
                int already = 0;
                for (int j = 0; j < i; ++j)
                    if ((nb_adj[i] & bit_of(j)) && (chosen[j] & bit_of(u))) ++already;
                if (h_com + already + rem_in_ni < 4) { ok = false; break; }
            }
            if (!ok) continue;
            chosen[i] = m;
            for (Mask t = m; t; t &= t - 1) ++cur_B[std::countr_zero(t)];
            self(self, i + 1);
            for (Mask t = m; t; t &= t - 1) --cur_B[std::countr_zero(t)];
            if (st.timed_out) return;
        }
    };
    bt(bt, 0);
}

} // namespace

int main(int argc, char** argv) {
    if (argc < 2) {
        std::fprintf(stderr, "Usage: %s <shard> [num_shards=20] [max_sec=0]\n", argv[0]);
        return 1;
    }
    int shard = std::atoi(argv[1]);
    int num_shards = (argc >= 3) ? std::atoi(argv[2]) : 20;
    int max_sec = (argc >= 4) ? std::atoi(argv[3]) : 0;
    if (num_shards <= 0 || shard < 0 || shard >= num_shards) return 1;

    auto t0 = std::chrono::steady_clock::now();
    std::vector<std::pair<int, int>> bp;
    auto canon = build_canon_b6_tri(bp);
    std::sort(canon.begin(), canon.end(), [](int a, int b) {
        return std::popcount(static_cast<unsigned>(a)) > std::popcount(static_cast<unsigned>(b));
    });
    std::printf("[shard %02d/%02d] n=15 deg(0)=8 canon_B6=%zu max_sec=%d\n",
                shard, num_shards, canon.size(), max_sec);
    std::fflush(stdout);

    WorkStats st{};
    size_t done = 0;
    for (int mode : {1, 2}) {
        Graph H = build_seed_H(mode);
        std::array<int, 8> need_B{};
        int sum_need = 0;
        for (int u = 0; u < 8; ++u) {
            need_B[u] = std::max(0, 7 - H.deg(u));
            sum_need += need_B[u];
        }
        std::vector<Mask> masks;
        for (Mask m = 0; m < 256u; ++m) {
            if (std::popcount(m) < 3) continue;
            if (has_clique_mask(H, m, 4)) continue;
            bool ok = true;
            for (int u = 0; u < 8; ++u)
                if ((H.adj[u] & ~m) == 0) { ok = false; break; }
            if (ok) masks.push_back(m);
        }
        for (int bm : canon) {
            solve_one_b6(mode, bm, bp, H, masks, need_B, sum_need, shard, num_shards, st, t0, max_sec);
            if (st.timed_out) break;
            ++done;
        }
        if (st.timed_out) break;
    }

    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::printf("[shard %02d/%02d %s t=%.2fs] (mode,bm)=%zu/%zu nodes=%lld full_checked=%lld dc_hits=%lld\n",
                shard, num_shards, st.timed_out ? "TIMEOUT" : "DONE", sec,
                done, canon.size() * 2,
                static_cast<long long>(st.nodes),
                static_cast<long long>(st.full_checked),
                static_cast<long long>(st.dc_hits));
    std::fflush(stdout);
    return 0;
}
