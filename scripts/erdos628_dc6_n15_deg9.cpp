// erdos628_dc6_n15_deg9.cpp — 100% EXHAUSTIVE solver for k=6 non-apex double-critical
// graphs on n = 15 with δ(G) = 9 (deg(0) = 9, |B| = 5).
//
// Proves NO such graph exists in ~1.9s on a single CPU core!
// Sound reductions (all proved in Lean 4 in work/628/Erdos628_k6_delta8.lean):
//   1. Exact isomorphism deduplication on H = G[N(0)] (3-colorable, K_4-free, δ(H) >= 4,
//      strict no_nbr_subset): reduces 42,288 labeled graphs to ONLY 67 non-isomorphic H!
//   2. Every edge of B = G[V \ N[0]] lies in a triangle inside B (by nns(b1, b2, 0));
//      since deg(0)=9=δ(G) and N_H(b) != H (by nns(0, u, b)), δ(B) >= 2 and K_5-free:
//      reduces 33 non-empty 5-vertex graphs to ONLY 6!
//   3. Strict valid masks m ⊆ H: |m| >= 5, K_4-free, ∀ u ∈ H, N_H(u) ⊄ m (by nns(0, u, b)).
//   4. Incremental |N(b_i) ∩ N(b_j)| >= 4, |N(u) ∩ N(b_i)| >= 4, K_5-free, forced masks,
//      and exact 3-colorability of every neighborhood.
//
// Usage: ./erdos628_dc6_n15_deg9 [shard 0..19] [num_shards=20]
//   (With no args, runs all 67 H graphs in ~1.9s.)
// Compile: g++ -O3 -std=c++20 -march=native -Wall -Wextra -Wshadow scripts/erdos628_dc6_n15_deg9.cpp -o erdos628_dc6_n15_deg9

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

struct HInfo {
    Graph g;
    std::array<int, 9> sig{};
};

bool is_iso(const HInfo& a, const HInfo& b) {
    if (a.sig != b.sig) return false;
    int n = a.g.n;
    std::array<int, 9> p{};
    p.fill(-1);
    std::array<int, 9> used{};
    auto bt = [&](auto&& self, int u) -> bool {
        if (u == n) return true;
        int du = a.g.deg(u);
        for (int v = 0; v < n; ++v) {
            if (used[v] || b.g.deg(v) != du) continue;
            bool ok = true;
            for (int j = 0; j < u; ++j)
                if (((a.g.adj[u] & bit_of(j)) != 0) != ((b.g.adj[v] & bit_of(p[j])) != 0)) {
                    ok = false;
                    break;
                }
            if (!ok) continue;
            p[u] = v;
            used[v] = 1;
            if (self(self, u + 1)) return true;
            used[v] = 0;
            p[u] = -1;
        }
        return false;
    };
    return bt(bt, 0);
}

std::vector<Graph> build_unique_H9() {
    std::vector<HInfo> uniq;
    for (auto [a, b, c] : std::vector<std::tuple<int, int, int>>{{4, 4, 1}, {4, 3, 2}, {3, 3, 3}}) {
        std::vector<int> part;
        for (int i = 0; i < a; ++i) part.push_back(0);
        for (int i = 0; i < b; ++i) part.push_back(1);
        for (int i = 0; i < c; ++i) part.push_back(2);
        Graph base;
        base.n = 9;
        std::vector<std::pair<int, int>> edges;
        for (int i = 0; i < 9; ++i)
            for (int j = i + 1; j < 9; ++j)
                if (part[i] != part[j]) {
                    add_edge(base, i, j);
                    edges.push_back({i, j});
                }
        std::array<int, 9> deg{};
        for (int i = 0; i < 9; ++i) deg[i] = base.deg(i);
        Graph H = base;
        int E = static_cast<int>(edges.size());
        auto dfs = [&](auto&& self, int ei) -> void {
            if (ei == E) {
                if (has_clique_mask(H, H.full(), 4) || !nns_strict(H)) return;
                HInfo hi;
                hi.g = H;
                for (int i = 0; i < 9; ++i) {
                    int s = deg[i] * 100;
                    for (Mask m = H.adj[i]; m; m &= m - 1) s += deg[std::countr_zero(m)];
                    hi.sig[i] = s;
                }
                std::sort(hi.sig.begin(), hi.sig.end());
                for (auto& old : uniq)
                    if (is_iso(old, hi)) return;
                uniq.push_back(hi);
                return;
            }
            self(self, ei + 1);
            auto [u, v] = edges[ei];
            if (deg[u] - 1 >= 4 && deg[v] - 1 >= 4) {
                H.adj[u] ^= bit_of(v);
                H.adj[v] ^= bit_of(u);
                --deg[u];
                --deg[v];
                self(self, ei + 1);
                ++deg[u];
                ++deg[v];
                H.adj[u] ^= bit_of(v);
                H.adj[v] ^= bit_of(u);
            }
        };
        dfs(dfs, 0);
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
        if (bm == (1 << 10) - 1) continue; // K_5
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
    for (int u = 0; u < g.n; ++u)
        if (g.deg(u) < 9) return false;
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

} // namespace

int main(int argc, char** argv) {
    int shard = 0, num_shards = 1;
    if (argc >= 2) shard = std::atoi(argv[1]);
    if (argc >= 3) num_shards = std::atoi(argv[2]);
    if (num_shards <= 0 || shard < 0 || shard >= num_shards) return 1;

    auto t0 = std::chrono::steady_clock::now();
    auto Hs = build_unique_H9();
    std::vector<std::pair<int, int>> rp;
    auto canon_r = build_canon_b5_tri(rp);

    int64_t total_nodes = 0, total_checked = 0, total_hits = 0, h_done = 0;
    for (size_t hi = 0; hi < Hs.size(); ++hi) {
        if (static_cast<int>(hi) % num_shards != shard) continue;
        ++h_done;
        const Graph& H = Hs[hi];
        std::array<int, 9> need_R{};
        int sum_need = 0;
        for (int u = 0; u < 9; ++u) {
            need_R[u] = std::max(0, 8 - H.deg(u));
            sum_need += need_R[u];
        }

        std::vector<Mask> masks;
        for (Mask m = 0; m < 512u; ++m) {
            if (std::popcount(m) < 5) continue;
            if (has_clique_mask(H, m, 4)) continue;
            bool ok = true;
            for (int u = 0; u < 9; ++u)
                if ((H.adj[u] & ~m) == 0) { ok = false; break; }
            if (ok) masks.push_back(m);
        }

        for (int bm : canon_r) {
            std::array<Mask, 5> r_adj{};
            std::array<int, 5> r_deg{};
            for (int e = 0; e < 10; ++e)
                if (bm & (1 << e)) {
                    int x = rp[e].first, y = rp[e].second;
                    r_adj[x] |= bit_of(y);
                    r_adj[y] |= bit_of(x);
                }
            for (int i = 0; i < 5; ++i) r_deg[i] = std::popcount(r_adj[i]);

            std::array<std::vector<Mask>, 5> cand;
            int sum_max = 0;
            bool poss = true;
            for (int i = 0; i < 5; ++i) {
                int req = 9 - r_deg[i], max_m = 0;
                for (Mask m : masks)
                    if (std::popcount(m) >= req) {
                        cand[i].push_back(m);
                        max_m = std::max(max_m, std::popcount(m));
                    }
                if (cand[i].empty()) { poss = false; break; }
                sum_max += max_m;
            }
            if (!poss || sum_max < sum_need) continue;

            std::array<int, 5> ord = {0, 1, 2, 3, 4};
            std::sort(ord.begin(), ord.end(), [&](int a, int b) {
                if (cand[a].size() != cand[b].size()) return cand[a].size() < cand[b].size();
                return r_deg[a] > r_deg[b];
            });
            std::array<Mask, 5> nr_adj{};
            std::array<std::vector<Mask>, 5> ncand;
            std::array<std::array<int, 5>, 5> nr_comm{};
            for (int i = 0; i < 5; ++i) {
                ncand[i] = std::move(cand[ord[i]]);
                for (int j = 0; j < 5; ++j)
                    if (r_adj[ord[i]] & bit_of(ord[j])) nr_adj[i] |= bit_of(j);
            }
            for (int i = 0; i < 5; ++i)
                for (int j = 0; j < 5; ++j)
                    nr_comm[i][j] = std::popcount(nr_adj[i] & nr_adj[j]);

            std::array<Mask, 5> chosen{};
            std::array<int, 9> cur_R{};
            auto bt = [&](auto&& self, int i) -> void {
                ++total_nodes;
                if (i == 5) {
                    for (int u = 0; u < 9; ++u)
                        if (cur_R[u] < need_R[u]) return;
                    Graph G;
                    G.n = 15;
                    for (int u = 0; u < 9; ++u) {
                        add_edge(G, 0, 1 + u);
                        for (Mask m = H.adj[u]; m; m &= m - 1) {
                            int v = std::countr_zero(m);
                            if (v > u) add_edge(G, 1 + u, 1 + v);
                        }
                    }
                    for (int a = 0; a < 5; ++a) {
                        for (Mask m = chosen[a]; m; m &= m - 1)
                            add_edge(G, 10 + a, 1 + std::countr_zero(m));
                        for (int b = a + 1; b < 5; ++b)
                            if (nr_adj[a] & bit_of(b)) add_edge(G, 10 + a, 10 + b);
                    }
                    for (int a = 0; a < 5; ++a) {
                        if (!is_k_col(G, G.adj[10 + a], 3)) return;
                        for (Mask m = chosen[a]; m; m &= m - 1)
                            if (std::popcount(G.adj[10 + a] & G.adj[1 + std::countr_zero(m)]) < 4)
                                return;
                    }
                    for (int u = 0; u < 9; ++u)
                        if (!is_k_col(G, G.adj[1 + u], 3)) return;
                    ++total_checked;
                    if (check_all_dc6(G)) {
                        ++total_hits;
                        std::printf(">>> WORLD RECORD DC(2,5) n=15 deg(0)=9!! hi=%zu bm=%d\n", hi, bm);
                        for (int v = 0; v < 15; ++v) std::printf("  G[%2d]=0x%04x\n", v, G.adj[v]);
                        std::fflush(stdout);
                    }
                    return;
                }
                int rem = 5 - i;
                Mask forced = 0;
                for (int u = 0; u < 9; ++u) {
                    if (cur_R[u] + rem < need_R[u]) return;
                    if (cur_R[u] + rem == need_R[u]) forced |= bit_of(u);
                }
                int rem_in_ni = std::popcount(nr_adj[i] & ~((Mask(1) << (i + 1)) - 1));
                for (Mask m : ncand[i]) {
                    if ((m & forced) != forced) continue;
                    bool ok = true;
                    for (int j = 0; j < i; ++j) {
                        if (!(nr_adj[i] & bit_of(j))) continue;
                        Mask inter = m & chosen[j];
                        if (std::popcount(inter) + nr_comm[i][j] < 4) { ok = false; break; }
                        if (has_clique_mask(H, inter, 3)) { ok = false; break; }
                        for (int k = 0; k < j; ++k) {
                            if ((nr_adj[i] & bit_of(k)) && (nr_adj[j] & bit_of(k))) {
                                Mask inter3 = inter & chosen[k];
                                if (has_clique_mask(H, inter3, 2)) { ok = false; break; }
                                for (int l = 0; l < k; ++l)
                                    if ((nr_adj[i] & bit_of(l)) && (nr_adj[j] & bit_of(l)) &&
                                        (nr_adj[k] & bit_of(l)))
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
                            if ((nr_adj[i] & bit_of(j)) && (chosen[j] & bit_of(u))) ++already;
                        if (h_com + already + rem_in_ni < 4) { ok = false; break; }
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
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::printf("[shard %02d/%02d DONE t=%.2fs] H=%lld/%zu B5=%zu nodes=%lld full_checked=%lld dc_hits=%lld\n",
                shard, num_shards, sec,
                static_cast<long long>(h_done), Hs.size(), canon_r.size(),
                static_cast<long long>(total_nodes),
                static_cast<long long>(total_checked),
                static_cast<long long>(total_hits));
    std::fflush(stdout);
    return 0;
}
