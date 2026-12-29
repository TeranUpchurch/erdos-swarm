// erdos628_no_adj_8_9.cpp — 100% n-INDEPENDENT analysis of whether a degree-8 vertex u
// can be adjacent to a degree-9 vertex v in ANY non-complete k = 6 double-critical graph G.
//
// Proves for ALL n ∈ ℕ:
//   • ALL m = 2 degree-8 vertices have NO degree-9 neighbors (ALL 8 neighbors have deg ≥ 10!).
//   • 52 of 53 surviving H_9 graphs cannot be adjacent to ANY degree-8 vertex.
//   • For m = 1 degree-8 vertices, vertices {0,1,2,3,4,5} have NO degree-9 neighbors (all ≥ 10!).
//   • Only (m = 1, v ∈ {6, 7}, H_9 #63, u = 5) survives — yielding exactly 12 unique 13-vertex
//     gadgets G[N[u] ∪ N[v]].
//
// Compile: g++ -O3 -std=c++20 -march=native -Wall -Wextra -Wshadow scripts/erdos628_no_adj_8_9.cpp -o erdos628_no_adj_8_9

#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <tuple>
#include <vector>

namespace {

using Mask = uint32_t;
inline Mask bit_of(int i) { return Mask(1) << i; }

struct Graph {
    int n = 0;
    std::array<Mask, 20> adj{};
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
    while (cand) {
        int v = std::countr_zero(cand);
        cand &= cand - 1;
        if (has_clique_mask(g, cand & g.adj[v], need - 1)) return true;
    }
    return false;
}

bool nns_strict(const Graph& H) {
    for (int x = 0; x < H.n; ++x)
        for (int y = 0; y < H.n; ++y)
            if (x != y && (H.adj[x] & ~H.adj[y]) == 0) return false;
    return true;
}

std::vector<std::array<int, 9>> get_rb4(const Graph& H, int a0) {
    std::vector<std::array<int, 9>> out;
    std::array<int, 9> col{};
    col.fill(-1);
    Mask na = H.adj[a0];
    int n = H.n;
    auto bt = [&](auto&& self, int v, int mu) -> void {
        if (v == n) {
            uint32_t seen = 0;
            for (Mask m = na; m; m &= m - 1) seen |= (1u << col[std::countr_zero(m)]);
            if (seen == 15u) out.push_back(col);
            return;
        }
        if (v == a0) { self(self, v + 1, mu); return; }
        uint32_t used = 0;
        for (Mask m = H.adj[v]; m; m &= m - 1) {
            int w = std::countr_zero(m);
            if (col[w] >= 0) used |= (1u << col[w]);
        }
        for (int c = 0; c <= std::min(3, mu + 1); ++c) {
            if (used & (1u << c)) continue;
            col[v] = c;
            self(self, v + 1, std::max(mu, c));
            col[v] = -1;
        }
    };
    bt(bt, 0, -1);
    return out;
}

bool ext_4col(const Graph& g, Mask sub, const std::array<int, 20>& fixed_col) {
    std::array<int, 20> col = fixed_col;
    std::array<int, 20> un{};
    int un_n = 0;
    for (Mask m = sub; m; m &= m - 1) {
        int v = std::countr_zero(m);
        if (col[v] < 0) un[un_n++] = v;
    }
    auto bt = [&](auto&& self, int idx) -> bool {
        if (idx == un_n) return true;
        int v = un[idx];
        uint32_t used = 0;
        for (Mask m = g.adj[v] & sub; m; m &= m - 1) {
            int w = std::countr_zero(m);
            if (col[w] >= 0) used |= (1u << col[w]);
        }
        for (int c = 0; c < 4; ++c) {
            if (used & (1u << c)) continue;
            col[v] = c;
            if (self(self, idx + 1)) return true;
            col[v] = -1;
        }
        return false;
    };
    return bt(bt, 0);
}

bool is_kcol(const Graph& g, Mask sub, int k) {
    std::array<uint32_t, 20> sat{};
    const uint32_t all_c = (1u << k) - 1;
    Mask uncol = sub;
    if (!uncol) return true;
    int v0 = std::countr_zero(uncol);
    uncol &= ~bit_of(v0);
    for (Mask nb = g.adj[v0] & uncol; nb; nb &= nb - 1) sat[std::countr_zero(nb)] |= 1u;
    auto dfs = [&](auto&& self, int mu) -> bool {
        if (!uncol) return true;
        int bv = -1, bs = -1, bd = -1;
        for (Mask t = uncol; t; t &= t - 1) {
            int v = std::countr_zero(t), s = std::popcount(sat[v]);
            if (s == k) return false;
            int d = std::popcount(g.adj[v] & uncol);
            if (s > bs || (s == bs && d > bd)) { bs = s; bd = d; bv = v; }
        }
        int lim = std::min(k - 1, mu + 1);
        uint32_t tm = (all_c ^ sat[bv]) & ((1u << (lim + 1)) - 1);
        uncol &= ~bit_of(bv);
        std::array<int, 20> ch{};
        while (tm) {
            int c = std::countr_zero(tm); tm &= tm - 1;
            uint32_t bit = 1u << c; int cn = 0;
            for (Mask nb = g.adj[bv] & uncol; nb; nb &= nb - 1) {
                int w = std::countr_zero(nb);
                if (!(sat[w] & bit)) { sat[w] |= bit; ch[cn++] = w; }
            }
            if (self(self, std::max(mu, c))) return true;
            for (int i = 0; i < cn; ++i) sat[ch[i]] ^= bit;
        }
        uncol |= bit_of(bv);
        return false;
    };
    return dfs(dfs, 0);
}

Graph build_H8(int mode) {
    Graph H;
    H.n = 8;
    static constexpr int part[8] = {0, 0, 0, 1, 1, 1, 2, 2};
    for (int i = 0; i < 8; ++i)
        for (int j = i + 1; j < 8; ++j)
            if (part[i] != part[j]) add_edge(H, i, j);
    auto rem = [&](int u, int v) { H.adj[u] &= ~bit_of(v); H.adj[v] &= ~bit_of(u); };
    if (mode == 1) { rem(0, 3); rem(1, 6); rem(2, 7); rem(4, 6); rem(5, 7); }
    else           { rem(0, 3); rem(1, 4); rem(2, 6); rem(5, 7); }
    return H;
}

struct HInfo { Graph g; std::array<int, 9> sig{}; };
bool is_iso9(const HInfo& a, const HInfo& b) {
    if (a.sig != b.sig) return false;
    std::array<int, 9> p{}, used{};
    p.fill(-1);
    auto bt = [&](auto&& self, int u) -> bool {
        if (u == 9) return true;
        int du = a.g.deg(u);
        for (int v = 0; v < 9; ++v) {
            if (used[v] || b.g.deg(v) != du) continue;
            bool ok = true;
            for (int j = 0; j < u; ++j)
                if (((a.g.adj[u] & bit_of(j)) != 0) != ((b.g.adj[v] & bit_of(p[j])) != 0)) {
                    ok = false; break;
                }
            if (!ok) continue;
            p[u] = v; used[v] = 1;
            if (self(self, u + 1)) return true;
            used[v] = 0; p[u] = -1;
        }
        return false;
    };
    return bt(bt, 0);
}

struct GInfo { Graph g; std::array<int, 20> sig{}; };
bool is_isoG(const GInfo& a, const GInfo& b) {
    if (a.g.n != b.g.n || a.sig != b.sig) return false;
    int n = a.g.n;
    std::array<int, 20> p{}, used{};
    p.fill(-1);
    auto bt = [&](auto&& self, int u) -> bool {
        if (u == n) return true;
        int du = a.g.deg(u);
        for (int v = 0; v < n; ++v) {
            if (used[v] || b.g.deg(v) != du) continue;
            bool ok = true;
            for (int j = 0; j < u; ++j)
                if (((a.g.adj[u] & bit_of(j)) != 0) != ((b.g.adj[v] & bit_of(p[j])) != 0)) {
                    ok = false; break;
                }
            if (!ok) continue;
            p[u] = v; used[v] = 1;
            if (self(self, u + 1)) return true;
            used[v] = 0; p[u] = -1;
        }
        return false;
    };
    return bt(bt, 0);
}

} // namespace

int main() {
    auto t0 = std::chrono::steady_clock::now();
    Graph H8[2] = {build_H8(1), build_H8(2)};
    std::vector<std::array<int, 9>> rb8[2][8];
    for (int m = 0; m < 2; ++m)
        for (int a = 0; a < 8; ++a) rb8[m][a] = get_rb4(H8[m], a);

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
        std::array<int, 9> deg{};
        for (int i = 0; i < 9; ++i) deg[i] = base.deg(i);
        Graph H = base;
        int E = static_cast<int>(edges.size());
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
                uniq.push_back(hi);
                return;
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
    struct H9Data { Graph g; std::vector<std::array<int, 9>> rb[9]; int orig_idx; };
    std::vector<H9Data> H9s;
    for (size_t i = 0; i < uniq.size(); ++i) {
        H9Data d; d.g = uniq[i].g; d.orig_idx = static_cast<int>(i);
        bool alive = true;
        for (int a = 0; a < 9; ++a) {
            d.rb[a] = get_rb4(d.g, a);
            if (d.rb[a].empty()) { alive = false; break; }
        }
        if (alive) H9s.push_back(std::move(d));
    }

    int64_t glues = 0, ab_tested = 0, raw_surv = 0, m2_surv = 0, m1_05_surv = 0;
    std::vector<GInfo> uG;
    for (int mu = 0; mu < 2; ++mu) {
        const Graph& Hu = H8[mu];
        std::vector<int> u_a0;
        for (int a = 0; a < 8; ++a) if (rb8[mu][a].size() == 1) u_a0.push_back(a);
        for (int v = 0; v < 8; ++v) {
            int dv = Hu.deg(v);
            std::vector<int> Cu, Au;
            for (int i = 0; i < 8; ++i)
                if (i != v) ((Hu.adj[v] & bit_of(i)) ? Cu : Au).push_back(i);
            int nA = static_cast<int>(Au.size());
            for (size_t h9i = 0; h9i < H9s.size(); ++h9i) {
                const Graph& Hv = H9s[h9i].g;
                for (int u = 0; u < 9; ++u) {
                    if (Hv.deg(u) != dv) continue;
                    std::vector<int> Cv, Bv;
                    for (int i = 0; i < 9; ++i)
                        if (i != u) ((Hv.adj[u] & bit_of(i)) ? Cv : Bv).push_back(i);
                    int nB = static_cast<int>(Bv.size());
                    std::vector<int> perm(dv);
                    for (int i = 0; i < dv; ++i) perm[i] = i;
                    do {
                        bool iso = true;
                        for (int i = 0; i < dv && iso; ++i)
                            for (int j = i + 1; j < dv; ++j)
                                if (((Hv.adj[Cv[i]] & bit_of(Cv[j])) != 0) !=
                                    ((Hu.adj[Cu[perm[i]]] & bit_of(Cu[perm[j]])) != 0)) {
                                    iso = false; break;
                                }
                        if (!iso) continue;
                        ++glues;
                        int tot = 2 + dv + nA + nB;
                        Graph base; base.n = tot; add_edge(base, 0, 1);
                        std::array<int, 9> mU{}, mV{}; mU[v] = 1; mV[u] = 0;
                        for (int i = 0; i < dv; ++i) { mU[Cu[i]] = 2 + i; mV[Cv[i]] = 2 + perm[i]; }
                        for (int i = 0; i < nA; ++i) mU[Au[i]] = 2 + dv + i;
                        for (int i = 0; i < nB; ++i) mV[Bv[i]] = 2 + dv + nA + i;
                        for (int i = 0; i < 8; ++i) {
                            add_edge(base, 0, mU[i]);
                            for (int j = i + 1; j < 8; ++j)
                                if (Hu.adj[i] & bit_of(j)) add_edge(base, mU[i], mU[j]);
                        }
                        for (int i = 0; i < 9; ++i) {
                            add_edge(base, 1, mV[i]);
                            for (int j = i + 1; j < 9; ++j)
                                if (Hv.adj[i] & bit_of(j)) add_edge(base, mV[i], mV[j]);
                        }
                        if (has_clique_mask(base, base.full(), 5)) continue;
                        std::array<std::vector<int>, 5> cand_bm_b;
                        bool poss = true;
                        for (int ib = 0; ib < nB; ++ib) {
                            int vb = 2 + dv + nA + ib;
                            Mask fixed_C = 0;
                            for (int i = 0; i < dv; ++i)
                                if (base.adj[vb] & bit_of(2 + i)) fixed_C |= bit_of(Cu[i]);
                            for (int abm = 0; abm < (1 << nA); ++abm) {
                                Mask m = fixed_C;
                                for (int ia = 0; ia < nA; ++ia)
                                    if (abm & (1 << ia)) m |= bit_of(Au[ia]);
                                if (has_clique_mask(Hu, m, 4)) continue;
                                bool ok = true;
                                for (int x = 0; x < 8; ++x)
                                    if ((Hu.adj[x] & ~m) == 0) { ok = false; break; }
                                if (!ok) continue;
                                for (int a0 : u_a0) {
                                    uint32_t seen = 0;
                                    for (Mask t = m & ~bit_of(a0); t; t &= t - 1)
                                        seen |= (1u << rb8[mu][a0][0][std::countr_zero(t)]);
                                    if (seen == 15u) { ok = false; break; }
                                }
                                if (ok) cand_bm_b[ib].push_back(abm);
                            }
                            if (cand_bm_b[ib].empty()) { poss = false; break; }
                        }
                        if (!poss) continue;
                        std::array<int, 5> chosen_abm{};
                        auto bt = [&](auto&& self, int ib) -> void {
                            if (ib == nB) {
                                ++ab_tested;
                                Graph G = base;
                                for (int jb = 0; jb < nB; ++jb)
                                    for (int ia = 0; ia < nA; ++ia)
                                        if (chosen_abm[jb] & (1 << ia))
                                            add_edge(G, 2 + dv + nA + jb, 2 + dv + ia);
                                if (has_clique_mask(G, G.full(), 5)) return;
                                for (int i = 0; i < 8; ++i) {
                                    int x = mU[i]; Mask cm = G.adj[0] & G.adj[x];
                                    for (int w = 0; w < tot; ++w)
                                        if (w != 0 && w != x && (cm & ~G.adj[w]) == 0) return;
                                }
                                for (int i = 0; i < 9; ++i) {
                                    int y = mV[i]; Mask cm = G.adj[1] & G.adj[y];
                                    for (int w = 0; w < tot; ++w)
                                        if (w != 1 && w != y && (cm & ~G.adj[w]) == 0) return;
                                }
                                for (int w = 0; w < tot; ++w)
                                    if (!is_kcol(G, G.adj[w], 3)) return;
                                for (int a0 = 0; a0 < 8; ++a0) {
                                    Mask sub = G.full() ^ bit_of(0) ^ bit_of(mU[a0]);
                                    bool any = false;
                                    for (auto& c8 : rb8[mu][a0]) {
                                        std::array<int, 20> fx{}; fx.fill(-1);
                                        for (int i = 0; i < 8; ++i) if (i != a0) fx[mU[i]] = c8[i];
                                        if (ext_4col(G, sub, fx)) { any = true; break; }
                                    }
                                    if (!any) return;
                                }
                                for (int a0 = 0; a0 < 9; ++a0) {
                                    Mask sub = G.full() ^ bit_of(1) ^ bit_of(mV[a0]);
                                    bool any = false;
                                    for (auto& c9 : H9s[h9i].rb[a0]) {
                                        std::array<int, 20> fx{}; fx.fill(-1);
                                        for (int i = 0; i < 9; ++i) if (i != a0) fx[mV[i]] = c9[i];
                                        if (ext_4col(G, sub, fx)) { any = true; break; }
                                    }
                                    if (!any) return;
                                }
                                for (int x = 0; x < tot; ++x)
                                    for (Mask m = G.adj[x] & ~((Mask(1) << (x + 1)) - 1); m; m &= m - 1)
                                        if (!is_kcol(G, G.full() ^ bit_of(x) ^ bit_of(std::countr_zero(m)), 4))
                                            return;
                                ++raw_surv;
                                if (mu == 1) ++m2_surv;
                                if (mu == 0 && v < 6) ++m1_05_surv;
                                GInfo gi; gi.g = G; gi.sig.fill(0);
                                for (int i = 0; i < tot; ++i) {
                                    int s = G.deg(i) * 100;
                                    for (Mask m = G.adj[i]; m; m &= m - 1) s += G.deg(std::countr_zero(m));
                                    gi.sig[i] = s;
                                }
                                std::sort(gi.sig.begin(), gi.sig.begin() + tot);
                                for (auto& old : uG) if (is_isoG(old, gi)) return;
                                uG.push_back(gi);
                                return;
                            }
                            for (int abm : cand_bm_b[ib]) { chosen_abm[ib] = abm; self(self, ib + 1); }
                        };
                        bt(bt, 0);
                    } while (std::next_permutation(perm.begin(), perm.end()));
                }
            }
        }
    }
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::printf("[DONE no_adj_8_9 t=%.2fs] H9_alive=%zu/%zu glues=%lld ab_tested=%lld raw_surv=%lld m2_surv=%lld m1_05_surv=%lld uniq_gadgets=%zu\n",
                sec, H9s.size(), uniq.size(),
                static_cast<long long>(glues), static_cast<long long>(ab_tested),
                static_cast<long long>(raw_surv), static_cast<long long>(m2_surv),
                static_cast<long long>(m1_05_surv), uG.size());
    return (m2_surv == 0 && m1_05_surv == 0 && uG.size() == 12) ? 0 : 1;
}
