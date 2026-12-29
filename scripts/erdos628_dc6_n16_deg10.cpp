// erdos628_dc6_n16_deg10.cpp — 100% EXHAUSTIVE solver for k = 6 non-apex double-critical
// graphs on n = 16 with δ(G) = 10 (deg(0) = 10, |B| = 5).
//
// Sound reductions (all proved in Lean 4 in work/628/):
//   1. Exact missing-edge antichain + isomorphism dedup on H = G[N(0)] (3-col, δ(H)>=4,
//      strict nns): ALL 5 feasible 3-color partitions {(5,5,0),(5,4,1),(5,3,2),(4,4,2),(4,3,3)}
//      yield EXACTLY 2,040 non-isomorphic H_10 graphs in ~1.7s!
//      (Note: (6,4,0), (6,3,1), (6,2,2) have max_miss_A = 0 => 0 graphs by strict nns!)
//   2. Every edge of B = G[V \ N[0]] lies in a triangle inside B (by nns(b1, b2, 0)),
//      δ(B) >= 2 (by nns(0, u, b) and deg(0) = δ(G)), K_5-free: ONLY 6 B_5 graphs!
//   3. Strict valid masks m ⊆ H: |m| >= 6 (since deg_B(b) <= 4 => |m| >= 10 - 4 = 6),
//      K_4-free, ∀ u ∈ H, N_H(u) ⊄ m.
//   4. Incremental |N∩N|>=4, K_5-free, forced masks, 3-col(N(v)), full DC6 check.
//
// Usage: ./erdos628_dc6_n16_deg10 [shard 0..num_shards-1] [num_shards=1]
// Compile: g++ -O3 -std=c++20 -march=native -Wall -Wextra -Wshadow scripts/erdos628_dc6_n16_deg10.cpp -o erdos628_dc6_n16_deg10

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

bool nns_strict(const Graph& H) {
    for (int x = 0; x < H.n; ++x)
        for (int y = 0; y < H.n; ++y)
            if (x != y && (H.adj[x] & ~H.adj[y]) == 0) return false;
    return true;
}

struct HInfo { Graph g; std::array<int, 10> sig{}; };
bool is_iso10(const HInfo& a, const HInfo& b) {
    if (a.sig != b.sig) return false;
    std::array<int, 10> p{}, used{}; p.fill(-1);
    auto bt = [&](auto&& self, int u) -> bool {
        if (u == 10) return true;
        int du = a.g.deg(u);
        for (int v = 0; v < 10; ++v) {
            if (used[v] || b.g.deg(v) != du) continue;
            bool ok = true;
            for (int j = 0; j < u; ++j)
                if (((a.g.adj[u] & bit_of(j)) != 0) != ((b.g.adj[v] & bit_of(p[j])) != 0)) { ok = false; break; }
            if (!ok) continue;
            p[u] = v; used[v] = 1;
            if (self(self, u + 1)) return true;
            used[v] = 0; p[u] = -1;
        }
        return false;
    };
    return bt(bt, 0);
}

std::vector<Graph> build_unique_H10() {
    std::vector<HInfo> uniq;
    for (auto [a, b, c] : std::vector<std::tuple<int, int, int>>{{5, 5, 0}, {5, 4, 1}, {5, 3, 2}, {4, 4, 2}, {4, 3, 3}}) {
        Mask maskB = ((1u << b) - 1u) << a;
        Mask maskC = ((1u << c) - 1u) << (a + b);
        Mask maskBC = maskB | maskC;
        int max_mA = (10 - a) - 4;
        int max_mB = (10 - b) - 4;
        int max_mC = (10 - c) - 4;

        std::vector<Mask> candA;
        for (Mask m = 1; m < 1024u; ++m) {
            if (m & ~maskBC) continue;
            int pm = std::popcount(m);
            if (pm >= 1 && pm <= max_mA) candA.push_back(m);
        }
        std::array<Mask, 10> mA{};
        std::array<int, 10> miss_cnt{};
        std::vector<std::pair<int, int>> bc_edges;
        for (int i = a; i < a + b; ++i)
            for (int j = a + b; j < 10; ++j)
                bc_edges.push_back({i, j});
        int Ebc = static_cast<int>(bc_edges.size());

        auto bt_bc = [&](auto&& self, int ei, Graph& H) -> void {
            if (ei == Ebc) {
                if (!nns_strict(H)) return;
                HInfo hi; hi.g = H;
                for (int i = 0; i < 10; ++i) {
                    int s = H.deg(i) * 100;
                    for (Mask m = H.adj[i]; m; m &= m - 1) s += H.deg(std::countr_zero(m));
                    hi.sig[i] = s;
                }
                std::sort(hi.sig.begin(), hi.sig.end());
                for (auto& old : uniq) if (is_iso10(old, hi)) return;
                uniq.push_back(hi);
                return;
            }
            self(self, ei + 1, H);
            auto [u, v] = bc_edges[ei];
            if (miss_cnt[u] + 1 <= max_mB && miss_cnt[v] + 1 <= max_mC) {
                H.adj[u] ^= bit_of(v); H.adj[v] ^= bit_of(u);
                ++miss_cnt[u]; ++miss_cnt[v];
                self(self, ei + 1, H);
                --miss_cnt[u]; --miss_cnt[v];
                H.adj[u] ^= bit_of(v); H.adj[v] ^= bit_of(u);
            }
        };

        auto bt_A = [&](auto&& self, int idx, int start) -> void {
            if (idx == a) {
                Graph H; H.n = 10;
                for (int i = 0; i < 10; ++i)
                    for (int j = i + 1; j < 10; ++j) {
                        int pi = (i < a) ? 0 : ((i < a + b) ? 1 : 2);
                        int pj = (j < a) ? 0 : ((j < a + b) ? 1 : 2);
                        if (pi != pj) add_edge(H, i, j);
                    }
                for (int i = 0; i < a; ++i)
                    for (Mask t = mA[i]; t; t &= t - 1) {
                        int v = std::countr_zero(t);
                        H.adj[i] ^= bit_of(v); H.adj[v] ^= bit_of(i);
                    }
                bt_bc(bt_bc, 0, H);
                return;
            }
            for (int ci = start; ci < static_cast<int>(candA.size()); ++ci) {
                Mask m = candA[ci];
                bool ok = true;
                for (int j = 0; j < idx; ++j)
                    if ((mA[j] & ~m) == 0 || (m & ~mA[j]) == 0) { ok = false; break; }
                if (!ok) continue;
                for (Mask t = m; t; t &= t - 1) {
                    int v = std::countr_zero(t);
                    int lim = (v < a + b) ? max_mB : max_mC;
                    if (miss_cnt[v] + 1 > lim) { ok = false; break; }
                }
                if (!ok) continue;
                mA[idx] = m;
                for (Mask t = m; t; t &= t - 1) ++miss_cnt[std::countr_zero(t)];
                self(self, idx + 1, ci + 1);
                for (Mask t = m; t; t &= t - 1) --miss_cnt[std::countr_zero(t)];
            }
        };
        bt_A(bt_A, 0, 0);
    }
    std::vector<Graph> out;
    out.reserve(uniq.size());
    for (auto& hi : uniq) out.push_back(hi.g);
    return out;
}

std::vector<int> build_canon_b5_tri(std::vector<std::pair<int, int>>& rp) {
    rp.clear();
    std::array<std::array<int, 5>, 5> eidx{};
    for (int i = 0; i < 5; ++i)
        for (int j = i + 1; j < 5; ++j) {
            eidx[i][j] = eidx[j][i] = static_cast<int>(rp.size());
            rp.push_back({i, j});
        }
    std::vector<bool> seen(1 << 10, false);
    std::vector<int> canon;
    std::vector<std::array<int, 5>> perms;
    std::array<int, 5> p = {0, 1, 2, 3, 4};
    do { perms.push_back(p); } while (std::next_permutation(p.begin(), p.end()));
    for (int bm = 1; bm < (1 << 10); ++bm) {
        if (seen[bm]) continue;
        for (auto& q : perms) {
            int nbm = 0;
            for (int e = 0; e < 10; ++e)
                if (bm & (1 << e)) nbm |= (1 << eidx[q[rp[e].first]][q[rp[e].second]]);
            seen[nbm] = true;
        }
        if (bm == (1 << 10) - 1) continue;
        std::array<Mask, 5> adj{};
        for (int e = 0; e < 10; ++e)
            if (bm & (1 << e)) {
                adj[rp[e].first] |= bit_of(rp[e].second);
                adj[rp[e].second] |= bit_of(rp[e].first);
            }
        bool ok = true;
        for (int i = 0; i < 5; ++i) {
            if (std::popcount(adj[i]) < 2) { ok = false; break; }
            for (Mask m = adj[i]; m; m &= m - 1) {
                int j = std::countr_zero(m);
                if (j > i && (adj[i] & adj[j]) == 0) { ok = false; break; }
            }
            if (!ok) break;
        }
        if (ok) canon.push_back(bm);
    }
    return canon;
}

bool check_all_dc6(const Graph& g) {
    const Mask f = g.full();
    if (has_clique_mask(g, f, 5)) return false;
    for (int u = 0; u < g.n; ++u) if (g.deg(u) < 10) return false;
    for (int u = 0; u < g.n; ++u) if (!is_k_col(g, g.adj[u], 3)) return false;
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

} // namespace

int main(int argc, char** argv) {
    int shard = (argc >= 2) ? std::atoi(argv[1]) : 0;
    int num_shards = (argc >= 3) ? std::atoi(argv[2]) : 1;
    if (num_shards <= 0 || shard < 0 || shard >= num_shards) return 1;

    auto t0 = std::chrono::steady_clock::now();
    auto Hs = build_unique_H10();
    std::vector<std::pair<int, int>> rp;
    auto canon_b5 = build_canon_b5_tri(rp);
    double tb = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::printf("[shard %02d/%02d] Built %zu unique H10 and %zu canon B5 in %.2fs\n",
                shard, num_shards, Hs.size(), canon_b5.size(), tb);
    std::fflush(stdout);

    int64_t total_nodes = 0, total_checked = 0, total_hits = 0, h_done = 0, h_lp_alive = 0;
    for (size_t hi = 0; hi < Hs.size(); ++hi) {
        if (static_cast<int>(hi) % num_shards != shard) continue;
        ++h_done;
        const Graph& H = Hs[hi];
        std::array<int, 10> need{};
        int sum_need = 0;
        for (int u = 0; u < 10; ++u) { need[u] = std::max(0, 9 - H.deg(u)); sum_need += need[u]; }

        std::vector<Mask> masks;
        int mx = 0;
        for (Mask mk = 0; mk < 1024u; ++mk) {
            if (std::popcount(mk) < 6) continue;
            if (has_clique_mask(H, mk, 4)) continue;
            bool ok = true;
            for (int u = 0; u < 10; ++u) if ((H.adj[u] & ~mk) == 0) { ok = false; break; }
            if (ok) { masks.push_back(mk); mx = std::max(mx, std::popcount(mk)); }
        }
        if (masks.empty() || 5 * mx < sum_need) continue;
        ++h_lp_alive;

        for (int bm : canon_b5) {
            std::array<Mask, 5> ba{};
            std::array<int, 5> bd{};
            for (int e = 0; e < 10; ++e)
                if (bm & (1 << e)) {
                    ba[rp[e].first] |= bit_of(rp[e].second);
                    ba[rp[e].second] |= bit_of(rp[e].first);
                }
            for (int i = 0; i < 5; ++i) bd[i] = std::popcount(ba[i]);

            std::array<std::vector<Mask>, 5> cand;
            int sum_max = 0;
            bool poss = true;
            for (int i = 0; i < 5; ++i) {
                int req = 10 - bd[i], mm = 0;
                for (Mask m : masks)
                    if (std::popcount(m) >= req) { cand[i].push_back(m); mm = std::max(mm, std::popcount(m)); }
                if (cand[i].empty()) { poss = false; break; }
                sum_max += mm;
            }
            if (!poss || sum_max < sum_need) continue;

            std::array<int, 5> ord = {0, 1, 2, 3, 4};
            std::sort(ord.begin(), ord.end(), [&](int a, int b) {
                if (cand[a].size() != cand[b].size()) return cand[a].size() < cand[b].size();
                return bd[a] > bd[b];
            });
            std::array<Mask, 5> nba{};
            std::array<std::vector<Mask>, 5> ncand;
            std::array<std::array<int, 5>, 5> nc{};
            for (int i = 0; i < 5; ++i) {
                ncand[i] = std::move(cand[ord[i]]);
                for (int j = 0; j < 5; ++j) if (ba[ord[i]] & bit_of(ord[j])) nba[i] |= bit_of(j);
            }
            for (int i = 0; i < 5; ++i)
                for (int j = 0; j < 5; ++j)
                    nc[i][j] = std::popcount(nba[i] & nba[j]);

            std::array<Mask, 5> ch{};
            std::array<int, 10> cur{};
            auto bt = [&](auto&& self, int i) -> void {
                ++total_nodes;
                if (i == 5) {
                    for (int u = 0; u < 10; ++u) if (cur[u] < need[u]) return;
                    Graph G; G.n = 16;
                    for (int u = 0; u < 10; ++u) {
                        add_edge(G, 0, 1 + u);
                        for (Mask m = H.adj[u]; m; m &= m - 1) {
                            int v = std::countr_zero(m);
                            if (v > u) add_edge(G, 1 + u, 1 + v);
                        }
                    }
                    for (int a = 0; a < 5; ++a) {
                        for (Mask m = ch[a]; m; m &= m - 1) add_edge(G, 11 + a, 1 + std::countr_zero(m));
                        for (int b = a + 1; b < 5; ++b) if (nba[a] & bit_of(b)) add_edge(G, 11 + a, 11 + b);
                    }
                    for (int a = 0; a < 5; ++a) {
                        if (!is_k_col(G, G.adj[11 + a], 3)) return;
                        for (Mask m = ch[a]; m; m &= m - 1)
                            if (std::popcount(G.adj[11 + a] & G.adj[1 + std::countr_zero(m)]) < 4) return;
                    }
                    for (int u = 0; u < 10; ++u) if (!is_k_col(G, G.adj[1 + u], 3)) return;
                    ++total_checked;
                    if (check_all_dc6(G)) {
                        ++total_hits;
                        std::printf(">>> WORLD RECORD DC(2,5) n=16 deg(0)=10!! hi=%zu bm=%d\n", hi, bm);
                        for (int v = 0; v < 16; ++v) std::printf("  G[%2d]=0x%04x\n", v, G.adj[v]);
                        std::fflush(stdout);
                    }
                    return;
                }
                int rem = 5 - i;
                Mask forced = 0;
                for (int u = 0; u < 10; ++u) {
                    if (cur[u] + rem < need[u]) return;
                    if (cur[u] + rem == need[u]) forced |= bit_of(u);
                }
                int rem_ni = std::popcount(nba[i] & ~((Mask(1) << (i + 1)) - 1));
                for (Mask m : ncand[i]) {
                    if ((m & forced) != forced) continue;
                    bool ok = true;
                    for (int j = 0; j < i; ++j) {
                        if (!(nba[i] & bit_of(j))) continue;
                        Mask inter = m & ch[j];
                        if (std::popcount(inter) + nc[i][j] < 4) { ok = false; break; }
                        if (has_clique_mask(H, inter, 3)) { ok = false; break; }
                        for (int k = 0; k < j; ++k) {
                            if ((nba[i] & bit_of(k)) && (nba[j] & bit_of(k))) {
                                Mask i3 = inter & ch[k];
                                if (has_clique_mask(H, i3, 2)) { ok = false; break; }
                                for (int l = 0; l < k; ++l)
                                    if ((nba[i] & bit_of(l)) && (nba[j] & bit_of(l)) && (nba[k] & bit_of(l)))
                                        if ((i3 & ch[l]) != 0) { ok = false; break; }
                                if (!ok) break;
                            }
                        }
                        if (!ok) break;
                    }
                    if (!ok) continue;
                    for (Mask t = m; t; t &= t - 1) {
                        int u = std::countr_zero(t);
                        int hc = std::popcount(H.adj[u] & m);
                        if (hc >= 4) continue;
                        int al = 0;
                        for (int j = 0; j < i; ++j)
                            if ((nba[i] & bit_of(j)) && (ch[j] & bit_of(u))) ++al;
                        if (hc + al + rem_ni < 4) { ok = false; break; }
                    }
                    if (!ok) continue;
                    ch[i] = m;
                    for (Mask t = m; t; t &= t - 1) ++cur[std::countr_zero(t)];
                    self(self, i + 1);
                    for (Mask t = m; t; t &= t - 1) --cur[std::countr_zero(t)];
                }
            };
            bt(bt, 0);
        }
    }
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::printf("[shard %02d/%02d DONE t=%.2fs] H=%lld/%zu lp_alive=%lld B5=%zu nodes=%lld full_checked=%lld dc_hits=%lld\n",
                shard, num_shards, sec,
                static_cast<long long>(h_done), Hs.size(), static_cast<long long>(h_lp_alive),
                canon_b5.size(), static_cast<long long>(total_nodes),
                static_cast<long long>(total_checked), static_cast<long long>(total_hits));
    std::fflush(stdout);
    return 0;
}
