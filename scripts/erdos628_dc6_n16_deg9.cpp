// erdos628_dc6_n16_deg9.cpp — 100% EXHAUSTIVE solver for k = 6 non-apex double-critical
// graphs on n = 16 with δ(G) = 9 (deg(0) = 9, |B| = 6).
//
// Sound reductions (all proved in Lean 4 in work/628/):
//   1. Exact isomorphism dedup on H = G[N(0)] (3-col, K_4-free, δ(H)>=4, strict nns): 67 graphs.
//   2. Rainbow 4-coloring existence (every a0 ∈ H must have ≥ 1 rainbow 4-col of H - {a0}): 53 graphs.
//   3. All-a0 rainbow 4-col mask filter (every b ∈ B must have ≥ 1 valid color in ≥ 1 rb4(H, a0)):
//      leaves ONLY 16 H9 graphs with 6 * max|m| >= need_sum (all 16 have 78..144 masks!).
//   4. Every edge of B = G[V \ N[0]] lies in a triangle inside B, δ(B)>=2, K_5-free: ONLY 28 B6 graphs.
//   5. Exact unique-3col S-independence (every one of the 16 H9 has a unique 3-coloring,
//      and δ(B) >= 9 - max|m| >= 3 => S is an independent set in G!).
//   6. Incremental |N∩N|>=4, K_5-free, forced masks, twin symmetry breaking, 3-col(N(v)), full DC6 check.
//
// Usage: ./erdos628_dc6_n16_deg9 [shard 0..num_shards-1] [num_shards=1]
// Compile: g++ -O3 -std=c++20 -march=native -Wall -Wextra -Wshadow scripts/erdos628_dc6_n16_deg9.cpp -o erdos628_dc6_n16_deg9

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

std::vector<std::array<int, 10>> get_3cols(const Graph& H) {
    std::vector<std::array<int, 10>> out;
    std::array<int, 10> col{}; col.fill(-1);
    auto bt = [&](auto&& self, int v, int mu) -> void {
        if (v == H.n) { out.push_back(col); return; }
        uint32_t used = 0;
        for (Mask m = H.adj[v]; m; m &= m - 1) { int w = std::countr_zero(m); if (col[w] >= 0) used |= (1u << col[w]); }
        for (int c = 0; c <= std::min(2, mu + 1); ++c) {
            if (used & (1u << c)) continue;
            col[v] = c; self(self, v + 1, std::max(mu, c)); col[v] = -1;
        }
    };
    bt(bt, 0, -1); return out;
}

std::vector<std::array<int, 10>> get_rb4(const Graph& H, int a0) {
    std::vector<std::array<int, 10>> out;
    std::array<int, 10> col{}; col.fill(-1);
    Mask na = H.adj[a0];
    auto bt = [&](auto&& self, int v, int mu) -> void {
        if (v == H.n) {
            uint32_t seen = 0;
            for (Mask m = na; m; m &= m - 1) seen |= (1u << col[std::countr_zero(m)]);
            if (seen == 15u) out.push_back(col);
            return;
        }
        if (v == a0) { self(self, v + 1, mu); return; }
        uint32_t used = 0;
        for (Mask m = H.adj[v]; m; m &= m - 1) { int w = std::countr_zero(m); if (col[w] >= 0) used |= (1u << col[w]); }
        for (int c = 0; c <= std::min(3, mu + 1); ++c) {
            if (used & (1u << c)) continue;
            col[v] = c; self(self, v + 1, std::max(mu, c)); col[v] = -1;
        }
    };
    bt(bt, 0, -1); return out;
}

struct HInfo { Graph g; std::array<int, 9> sig{}; };
bool is_iso9(const HInfo& a, const HInfo& b) {
    if (a.sig != b.sig) return false;
    std::array<int, 9> p{}, used{}; p.fill(-1);
    auto bt = [&](auto&& self, int u) -> bool {
        if (u == 9) return true;
        int du = a.g.deg(u);
        for (int v = 0; v < 9; ++v) {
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

std::vector<Graph> build_unique_H9() {
    std::vector<HInfo> uniq;
    for (auto [a, b, c] : std::vector<std::tuple<int, int, int>>{{4, 4, 1}, {4, 3, 2}, {3, 3, 3}}) {
        std::vector<int> part;
        for (int i = 0; i < a; ++i) part.push_back(0);
        for (int i = 0; i < b; ++i) part.push_back(1);
        for (int i = 0; i < c; ++i) part.push_back(2);
        Graph base; base.n = 9;
        std::vector<std::pair<int, int>> edges;
        for (int i = 0; i < 9; ++i)
            for (int j = i + 1; j < 9; ++j)
                if (part[i] != part[j]) { add_edge(base, i, j); edges.push_back({i, j}); }
        std::array<int, 9> deg{}; for (int i = 0; i < 9; ++i) deg[i] = base.deg(i);
        Graph H = base; int E = static_cast<int>(edges.size());
        auto dfs = [&](auto&& self, int ei) -> void {
            if (ei == E) {
                if (has_clique_mask(H, H.full(), 4) || !nns_strict(H)) return;
                HInfo hi; hi.g = H;
                for (int i = 0; i < 9; ++i) {
                    int s = deg[i] * 100;
                    for (Mask m = H.adj[i]; m; m &= m - 1) s += deg[std::countr_zero(m)];
                    hi.sig[i] = s;
                }
                std::sort(hi.sig.begin(), hi.sig.end());
                for (auto& old : uniq) if (is_iso9(old, hi)) return;
                uniq.push_back(hi); return;
            }
            self(self, ei + 1);
            auto [u, v] = edges[ei];
            if (deg[u] - 1 >= 4 && deg[v] - 1 >= 4) {
                H.adj[u] ^= bit_of(v); H.adj[v] ^= bit_of(u); --deg[u]; --deg[v];
                self(self, ei + 1);
                ++deg[u]; ++deg[v]; H.adj[u] ^= bit_of(v); H.adj[v] ^= bit_of(u);
            }
        };
        dfs(dfs, 0);
    }
    std::vector<Graph> out;
    for (auto& hi : uniq) out.push_back(hi.g);
    return out;
}

std::vector<int> build_canon_b6_tri(std::vector<std::pair<int, int>>& bp) {
    bp.clear();
    std::array<std::array<int, 6>, 6> eidx{};
    for (int i = 0; i < 6; ++i)
        for (int j = i + 1; j < 6; ++j) {
            eidx[i][j] = eidx[j][i] = static_cast<int>(bp.size());
            bp.push_back({i, j});
        }
    std::vector<bool> seen(1 << 15, false);
    std::vector<int> canon;
    std::vector<std::array<int, 6>> perms;
    std::array<int, 6> p = {0, 1, 2, 3, 4, 5};
    do { perms.push_back(p); } while (std::next_permutation(p.begin(), p.end()));
    for (int bm = 1; bm < (1 << 15); ++bm) {
        if (seen[bm]) continue;
        for (auto& q : perms) {
            int nbm = 0;
            for (int e = 0; e < 15; ++e)
                if (bm & (1 << e)) nbm |= (1 << eidx[q[bp[e].first]][q[bp[e].second]]);
            seen[nbm] = true;
        }
        std::array<Mask, 6> adj{};
        for (int e = 0; e < 15; ++e)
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
                if (i != skip && std::popcount(adj[i] & ~bit_of(skip)) != 4) { all4 = false; break; }
            if (all4) { k5 = true; break; }
        }
        if (!k5) canon.push_back(bm);
    }
    return canon;
}

bool check_all_dc6(const Graph& g) {
    const Mask f = g.full();
    if (has_clique_mask(g, f, 5)) return false;
    for (int u = 0; u < g.n; ++u) if (g.deg(u) < 9) return false;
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
    auto Hs = build_unique_H9();
    std::vector<std::pair<int, int>> bp;
    auto canon_b6 = build_canon_b6_tri(bp);

    int64_t total_nodes = 0, total_checked = 0, total_hits = 0;
    int alive_idx = 0;
    for (size_t hi = 0; hi < Hs.size(); ++hi) {
        const Graph& H = Hs[hi];
        std::vector<std::array<int, 10>> rbs[9];
        bool ok_h = true;
        for (int a = 0; a < 9; ++a) {
            rbs[a] = get_rb4(H, a);
            if (rbs[a].empty()) { ok_h = false; break; }
        }
        if (!ok_h) continue;

        std::array<int, 9> need{};
        int sum_need = 0;
        for (int u = 0; u < 9; ++u) { need[u] = std::max(0, 8 - H.deg(u)); sum_need += need[u]; }

        std::vector<Mask> masks;
        int mx = 0;
        for (Mask mk = 0; mk < 512u; ++mk) {
            if (std::popcount(mk) < 4 || has_clique_mask(H, mk, 4)) continue;
            bool ok = true;
            for (int u = 0; u < 9; ++u) if ((H.adj[u] & ~mk) == 0) { ok = false; break; }
            if (!ok) continue;
            for (int a0 = 0; a0 < 9 && ok; ++a0) {
                bool any = false;
                for (auto& c : rbs[a0]) {
                    uint32_t seen = 0;
                    for (Mask t = mk & ~bit_of(a0); t; t &= t - 1) seen |= (1u << c[std::countr_zero(t)]);
                    if (seen != 15u) { any = true; break; }
                }
                if (!any) ok = false;
            }
            if (ok) { masks.push_back(mk); mx = std::max(mx, std::popcount(mk)); }
        }
        if (6 * mx < sum_need) continue;
        int my_idx = alive_idx++;
        if (my_idx % num_shards != shard) continue;

        auto c3s = get_3cols(H);
        bool uniq3 = (c3s.size() == 1);
        Mask P[3] = {0, 0, 0};
        if (uniq3) {
            for (int u = 0; u < 9; ++u) P[c3s[0][u]] |= bit_of(u);
        }
        auto is_S = [&](Mask m) { return uniq3 && (m & P[0]) && (m & P[1]) && (m & P[2]); };
        // Also precompute unique-a0 forced color mask for fast pairwise check!
        std::vector<std::pair<int, std::array<int, 10>>> u_rbs;
        for (int a0 = 0; a0 < 9; ++a0) if (rbs[a0].size() == 1) u_rbs.push_back({a0, rbs[a0][0]});

        int64_t h_nodes = 0, h_chk = 0, h_hits = 0;
        auto th = std::chrono::steady_clock::now();

        for (int bm : canon_b6) {
            std::array<Mask, 6> ba{};
            std::array<int, 6> bd{};
            for (int e = 0; e < 15; ++e)
                if (bm & (1 << e)) {
                    ba[bp[e].first] |= bit_of(bp[e].second);
                    ba[bp[e].second] |= bit_of(bp[e].first);
                }
            int min_bd = 6;
            for (int i = 0; i < 6; ++i) { bd[i] = std::popcount(ba[i]); min_bd = std::min(min_bd, bd[i]); }
            if (min_bd < 9 - mx) continue;

            std::array<std::vector<Mask>, 6> cand;
            int sum_max = 0;
            bool poss = true;
            for (int i = 0; i < 6; ++i) {
                int req = 9 - bd[i], mm = 0;
                for (Mask m : masks)
                    if (std::popcount(m) >= req) { cand[i].push_back(m); mm = std::max(mm, std::popcount(m)); }
                if (cand[i].empty()) { poss = false; break; }
                sum_max += mm;
            }
            if (!poss || sum_max < sum_need) continue;

            std::array<int, 6> ord = {0, 1, 2, 3, 4, 5};
            std::sort(ord.begin(), ord.end(), [&](int a, int b) {
                if (cand[a].size() != cand[b].size()) return cand[a].size() < cand[b].size();
                return bd[a] > bd[b];
            });
            std::array<Mask, 6> nba{};
            std::array<std::vector<Mask>, 6> ncand;
            std::array<std::array<int, 6>, 6> nc{};
            for (int i = 0; i < 6; ++i) {
                ncand[i] = std::move(cand[ord[i]]);
                for (int j = 0; j < 6; ++j) if (ba[ord[i]] & bit_of(ord[j])) nba[i] |= bit_of(j);
            }
            for (int i = 0; i < 6; ++i)
                for (int j = 0; j < 6; ++j)
                    nc[i][j] = std::popcount(nba[i] & nba[j]);

            std::array<int, 6> tp{}; tp.fill(-1);
            for (int j = 1; j < 6; ++j)
                for (int i = j - 1; i >= 0; --i)
                    if ((nba[i] & ~(bit_of(i) | bit_of(j))) == (nba[j] & ~(bit_of(i) | bit_of(j)))) {
                        tp[j] = i; break;
                    }

            std::array<Mask, 6> ch{};
            std::array<int, 9> cur{};
            auto bt = [&](auto&& self, int i) -> void {
                ++h_nodes;
                if (i == 6) {
                    for (int u = 0; u < 9; ++u) if (cur[u] < need[u]) return;
                    Graph G; G.n = 16;
                    for (int u = 0; u < 9; ++u) {
                        add_edge(G, 0, 1 + u);
                        for (Mask m = H.adj[u]; m; m &= m - 1) {
                            int v = std::countr_zero(m);
                            if (v > u) add_edge(G, 1 + u, 1 + v);
                        }
                    }
                    for (int a = 0; a < 6; ++a) {
                        for (Mask m = ch[a]; m; m &= m - 1) add_edge(G, 10 + a, 1 + std::countr_zero(m));
                        for (int b = a + 1; b < 6; ++b) if (nba[a] & bit_of(b)) add_edge(G, 10 + a, 10 + b);
                    }
                    for (int a = 0; a < 6; ++a) {
                        if (!is_k_col(G, G.adj[10 + a], 3)) return;
                        for (Mask m = ch[a]; m; m &= m - 1)
                            if (std::popcount(G.adj[10 + a] & G.adj[1 + std::countr_zero(m)]) < 4) return;
                    }
                    for (int u = 0; u < 9; ++u) if (!is_k_col(G, G.adj[1 + u], 3)) return;
                    ++h_chk;
                    if (check_all_dc6(G)) {
                        ++h_hits;
                        std::printf(">>> WORLD RECORD DC(2,5) n=16 deg(0)=9!! hi=%zu bm=%d\n", hi, bm);
                        for (int v = 0; v < 16; ++v) std::printf("  G[%2d]=0x%04x\n", v, G.adj[v]);
                        std::fflush(stdout);
                    }
                    return;
                }
                int rem = 6 - i;
                Mask forced = 0;
                for (int u = 0; u < 9; ++u) {
                    if (cur[u] + rem < need[u]) return;
                    if (cur[u] + rem == need[u]) forced |= bit_of(u);
                }
                int rem_ni = std::popcount(nba[i] & ~((Mask(1) << (i + 1)) - 1));
                Mask min_m = (tp[i] >= 0) ? ch[tp[i]] : 0u;
                for (Mask m : ncand[i]) {
                    if (m < min_m || (m & forced) != forced) continue;
                    bool ok = true;
                    bool mS = is_S(m);
                    for (int j = 0; j < i; ++j) {
                        if (!(nba[i] & bit_of(j))) continue;
                        if (mS && is_S(ch[j])) { ok = false; break; }
                        Mask inter = m & ch[j];
                        if (std::popcount(inter) + nc[i][j] < 4) { ok = false; break; }
                        if (has_clique_mask(H, inter, 3)) { ok = false; break; }
                        // Unique rainbow-4col forced color clash check
                        for (auto& [a0, c9] : u_rbs) {
                            uint32_t s1 = 0, s2 = 0;
                            for (Mask t = m & ~bit_of(a0); t; t &= t - 1) s1 |= (1u << c9[std::countr_zero(t)]);
                            for (Mask t = ch[j] & ~bit_of(a0); t; t &= t - 1) s2 |= (1u << c9[std::countr_zero(t)]);
                            uint32_t l1 = 15u ^ s1, l2 = 15u ^ s2;
                            if (l1 == l2 && std::popcount(l1) == 1) { ok = false; break; }
                        }
                        if (!ok) break;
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
        double sh = std::chrono::duration<double>(std::chrono::steady_clock::now() - th).count();
        std::printf("[H9 #%2zu (%2d/16) t=%.2fs] masks=%zu nodes=%lld chk=%lld hits=%lld\n",
                    hi, my_idx + 1, sh, masks.size(),
                    static_cast<long long>(h_nodes), static_cast<long long>(h_chk), static_cast<long long>(h_hits));
        std::fflush(stdout);
        total_nodes += h_nodes; total_checked += h_chk; total_hits += h_hits;
    }
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::printf("[shard %02d/%02d DONE t=%.2fs] nodes=%lld full_checked=%lld dc_hits=%lld\n",
                shard, num_shards, sec,
                static_cast<long long>(total_nodes),
                static_cast<long long>(total_checked),
                static_cast<long long>(total_hits));
    std::fflush(stdout);
    return 0;
}
