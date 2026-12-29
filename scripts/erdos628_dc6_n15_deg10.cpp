// erdos628_dc6_n15_deg10.cpp — 100% EXHAUSTIVE solver for k=6 non-apex double-critical
// graphs on n = 15 with δ(G) = 10 (deg(0) = 10, |B| = 4).
//
// Sound reductions (all proved in Lean 4 in work/628/):
//   1. Exact isomorphism deduplication on H = G[N(0)] (3-colorable, K_4-free, δ(H) >= 5,
//      strict no_nbr_subset).
//   2. Every edge of B = G[V \ N[0]] lies in a triangle inside B (by nns(b1, b2, 0))
//      and δ(B) >= 2 (by nns(0, u, b) and deg(0) = δ(G)): ONLY 2 graphs {K_4 - e, K_4}!
//   3. Strict valid masks m ⊆ H: |m| >= 7, K_4-free, ∀ u ∈ H, N_H(u) ⊄ m.
//   4. Full incremental |N∩N|>=4, K_5-free, forced masks, 3-col(N(v)), full DC6 check.
//
// Compile: g++ -O3 -std=c++20 -march=native -Wall -Wextra -Wshadow scripts/erdos628_dc6_n15_deg10.cpp -o erdos628_dc6_n15_deg10

#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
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
    std::array<int, 10> sig{};
};

bool is_iso(const HInfo& a, const HInfo& b) {
    if (a.sig != b.sig) return false;
    std::array<int, 10> p{};
    p.fill(-1);
    std::array<int, 10> used{};
    auto bt = [&](auto&& self, int u) -> bool {
        if (u == 10) return true;
        int du = a.g.deg(u);
        for (int v = 0; v < 10; ++v) {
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

bool check_all_dc6(const Graph& g) {
    const Mask f = g.full();
    if (has_clique_mask(g, f, 5)) return false;
    for (int u = 0; u < g.n; ++u)
        if (g.deg(u) < 10) return false;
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

int main() {
    auto t0 = std::chrono::steady_clock::now();
    std::vector<HInfo> uniq;
    int64_t raw_h = 0;
    for (auto [a, b, c] : std::vector<std::tuple<int, int, int>>{{5, 5, 0}, {5, 4, 1}, {5, 3, 2}, {4, 4, 2}, {4, 3, 3}}) {
        std::vector<int> part;
        for (int i = 0; i < a; ++i) part.push_back(0);
        for (int i = 0; i < b; ++i) part.push_back(1);
        for (int i = 0; i < c; ++i) part.push_back(2);
        Graph base;
        base.n = 10;
        std::vector<std::pair<int, int>> edges;
        for (int i = 0; i < 10; ++i)
            for (int j = i + 1; j < 10; ++j)
                if (part[i] != part[j]) {
                    add_edge(base, i, j);
                    edges.push_back({i, j});
                }
        std::array<int, 10> deg{};
        for (int i = 0; i < 10; ++i) deg[i] = base.deg(i);
        Graph H = base;
        int E = static_cast<int>(edges.size());
        auto dfs = [&](auto&& self, int ei) -> void {
            if (ei == E) {
                if (has_clique_mask(H, H.full(), 4) || !nns_strict(H)) return;
                ++raw_h;
                HInfo hi;
                hi.g = H;
                for (int i = 0; i < 10; ++i) {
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
            if (deg[u] - 1 >= 5 && deg[v] - 1 >= 5) {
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

    // B_4 with every edge in a triangle and δ(B) >= 2: ONLY {K_4 - e, K_4}.
    std::vector<std::array<Mask, 4>> Bs;
    {
        std::array<Mask, 4> a{};
        a[0] = bit_of(2) | bit_of(3);
        a[1] = bit_of(2) | bit_of(3);
        a[2] = bit_of(0) | bit_of(1) | bit_of(3);
        a[3] = bit_of(0) | bit_of(1) | bit_of(2);
        Bs.push_back(a);
    }
    {
        std::array<Mask, 4> a{};
        for (int i = 0; i < 4; ++i) a[i] = 15u ^ bit_of(i);
        Bs.push_back(a);
    }

    int64_t nodes = 0, chk = 0, hits = 0;
    for (size_t hi = 0; hi < uniq.size(); ++hi) {
        const Graph& H = uniq[hi].g;
        std::array<int, 10> need{};
        for (int u = 0; u < 10; ++u) need[u] = std::max(0, 9 - H.deg(u));
        std::vector<Mask> masks;
        for (Mask m = 0; m < 1024u; ++m) {
            if (std::popcount(m) < 7) continue;
            if (has_clique_mask(H, m, 4)) continue;
            bool ok = true;
            for (int u = 0; u < 10; ++u)
                if ((H.adj[u] & ~m) == 0) { ok = false; break; }
            if (ok) masks.push_back(m);
        }
        for (const auto& ba : Bs) {
            std::array<std::vector<Mask>, 4> cand;
            bool poss = true;
            for (int i = 0; i < 4; ++i) {
                int req = 10 - std::popcount(ba[i]);
                for (Mask m : masks)
                    if (std::popcount(m) >= req) cand[i].push_back(m);
                if (cand[i].empty()) { poss = false; break; }
            }
            if (!poss) continue;
            std::array<Mask, 4> chosen{};
            std::array<int, 10> cur{};
            auto bt = [&](auto&& self, int i) -> void {
                ++nodes;
                if (i == 4) {
                    for (int u = 0; u < 10; ++u)
                        if (cur[u] < need[u]) return;
                    if (std::popcount(ba[0]) == 3 &&
                        (chosen[0] & chosen[1] & chosen[2] & chosen[3]) != 0)
                        return;
                    Graph G;
                    G.n = 15;
                    for (int u = 0; u < 10; ++u) {
                        add_edge(G, 0, 1 + u);
                        for (Mask m = H.adj[u]; m; m &= m - 1) {
                            int v = std::countr_zero(m);
                            if (v > u) add_edge(G, 1 + u, 1 + v);
                        }
                    }
                    for (int a = 0; a < 4; ++a) {
                        for (Mask m = chosen[a]; m; m &= m - 1)
                            add_edge(G, 11 + a, 1 + std::countr_zero(m));
                        for (int b = a + 1; b < 4; ++b)
                            if (ba[a] & bit_of(b)) add_edge(G, 11 + a, 11 + b);
                    }
                    ++chk;
                    if (check_all_dc6(G)) {
                        ++hits;
                        std::printf(">>> WORLD RECORD DC(2,5) n=15 deg(0)=10!! hi=%zu\n", hi);
                        for (int v = 0; v < 15; ++v) std::printf("  G[%2d]=0x%04x\n", v, G.adj[v]);
                        std::fflush(stdout);
                    }
                    return;
                }
                int rem = 4 - i;
                Mask forced = 0;
                for (int u = 0; u < 10; ++u) {
                    if (cur[u] + rem < need[u]) return;
                    if (cur[u] + rem == need[u]) forced |= bit_of(u);
                }
                for (Mask m : cand[i]) {
                    if ((m & forced) != forced) continue;
                    bool ok = true;
                    for (int j = 0; j < i; ++j) {
                        if (!(ba[i] & bit_of(j))) continue;
                        Mask inter = m & chosen[j];
                        if (std::popcount(inter) + std::popcount(ba[i] & ba[j]) < 4) { ok = false; break; }
                        if (has_clique_mask(H, inter, 3)) { ok = false; break; }
                        for (int k = 0; k < j; ++k) {
                            if ((ba[i] & bit_of(k)) && (ba[j] & bit_of(k))) {
                                if (has_clique_mask(H, inter & chosen[k], 2)) { ok = false; break; }
                            }
                        }
                        if (!ok) break;
                    }
                    if (!ok) continue;
                    chosen[i] = m;
                    for (Mask t = m; t; t &= t - 1) ++cur[std::countr_zero(t)];
                    self(self, i + 1);
                    for (Mask t = m; t; t &= t - 1) --cur[std::countr_zero(t)];
                }
            };
            bt(bt, 0);
        }
    }
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::printf("[DONE n=15 deg(0)=10 t=%.3fs] raw_H=%lld uniq_H10=%zu B4=2 nodes=%lld full_checked=%lld dc_hits=%lld\n",
                sec, static_cast<long long>(raw_h), uniq.size(),
                static_cast<long long>(nodes), static_cast<long long>(chk), static_cast<long long>(hits));
    return 0;
}
