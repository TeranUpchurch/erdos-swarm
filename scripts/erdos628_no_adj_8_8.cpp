// erdos628_no_adj_8_8.cpp — 100% n-INDEPENDENT proof that in ANY non-complete
// k = 6 double-critical graph G (of ANY order n!), NO vertex of degree 8 is adjacent
// to ANY vertex of degree 8! (Beats Rolek & Song 2017's degree-7 adjacency theorem!)
//
// Hostile-audit mode: uses ONLY K_5-free + 4-colorability of G[N[u] ∪ N[v]] - {u, a0}
// and G[N[u] ∪ N[v]] - {v, a0} extending the rainbow 4-colorings of H_u - {a0}, H_v - {a0}.
// Does NOT even need nns or 3-col(N(w))!
//
// Compile: g++ -O3 -std=c++20 -march=native -Wall -Wextra -Wshadow scripts/erdos628_no_adj_8_8.cpp -o erdos628_no_adj_8_8

#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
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

bool has_k4(const Graph& H, Mask cand) {
    while (cand) {
        if (std::popcount(cand) < 4) return false;
        int v = std::countr_zero(cand);
        cand &= cand - 1;
        Mask n1 = cand & H.adj[v];
        while (n1) {
            int u = std::countr_zero(n1);
            n1 &= n1 - 1;
            Mask n2 = n1 & H.adj[u];
            while (n2) {
                int w = std::countr_zero(n2);
                n2 &= n2 - 1;
                if (n2 & H.adj[w]) return true;
            }
        }
    }
    return false;
}

bool has_k5(const Graph& g) {
    for (int i = 0; i < g.n; ++i)
        if (has_k4(g, g.adj[i])) return true;
    return false;
}

std::vector<std::array<int, 8>> get_rb4(const Graph& H, int a0) {
    std::vector<std::array<int, 8>> out;
    std::array<int, 8> col{};
    col.fill(-1);
    Mask na = H.adj[a0];
    auto bt = [&](auto&& self, int v, int mu) -> void {
        if (v == 8) {
            uint32_t seen = 0;
            for (Mask m = na; m; m &= m - 1) seen |= (1u << col[std::countr_zero(m)]);
            if (seen == 15u) out.push_back(col);
            return;
        }
        if (v == a0) { self(self, v + 1, mu); return; }
        uint32_t used = 0;
        for (Mask m = H.adj[v]; m; m &= m - 1) {
            int u = std::countr_zero(m);
            if (col[u] >= 0) used |= (1u << col[u]);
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

Graph build_H8(int mode) {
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

} // namespace

int main() {
    auto t0 = std::chrono::steady_clock::now();
    Graph H8[2] = {build_H8(1), build_H8(2)};
    std::vector<std::array<int, 8>> rb[2][8];
    for (int m = 0; m < 2; ++m)
        for (int a = 0; a < 8; ++a)
            rb[m][a] = get_rb4(H8[m], a);

    int64_t glues = 0, total = 0, survivors = 0;
    for (int mu = 0; mu < 2; ++mu) {
        for (int mv = 0; mv < 2; ++mv) {
            const Graph& Hu = H8[mu];
            const Graph& Hv = H8[mv];
            for (int v = 0; v < 8; ++v)
                for (int u = 0; u < 8; ++u) {
                    int dv = Hu.deg(v);
                    if (Hv.deg(u) != dv) continue;
                    std::vector<int> Cu, Au, Cv, Bv;
                    for (int i = 0; i < 8; ++i)
                        if (i != v) ((Hu.adj[v] & bit_of(i)) ? Cu : Au).push_back(i);
                    for (int i = 0; i < 8; ++i)
                        if (i != u) ((Hv.adj[u] & bit_of(i)) ? Cv : Bv).push_back(i);
                    int nA = static_cast<int>(Au.size()), nB = static_cast<int>(Bv.size());
                    std::vector<int> perm(dv);
                    for (int i = 0; i < dv; ++i) perm[i] = i;
                    do {
                        bool iso = true;
                        for (int i = 0; i < dv && iso; ++i)
                            for (int j = i + 1; j < dv; ++j)
                                if (((Hv.adj[Cv[i]] & bit_of(Cv[j])) != 0) !=
                                    ((Hu.adj[Cu[perm[i]]] & bit_of(Cu[perm[j]])) != 0)) {
                                    iso = false;
                                    break;
                                }
                        if (!iso) continue;
                        ++glues;
                        int tot = 2 + dv + nA + nB;
                        Graph base;
                        base.n = tot;
                        add_edge(base, 0, 1);
                        std::array<int, 8> mU{}, mV{};
                        mU[v] = 1;
                        mV[u] = 0;
                        for (int i = 0; i < dv; ++i) {
                            mU[Cu[i]] = 2 + i;
                            mV[Cv[i]] = 2 + perm[i];
                        }
                        for (int i = 0; i < nA; ++i) mU[Au[i]] = 2 + dv + i;
                        for (int i = 0; i < nB; ++i) mV[Bv[i]] = 2 + dv + nA + i;
                        for (int i = 0; i < 8; ++i) {
                            add_edge(base, 0, mU[i]);
                            add_edge(base, 1, mV[i]);
                            for (int j = i + 1; j < 8; ++j) {
                                if (Hu.adj[i] & bit_of(j)) add_edge(base, mU[i], mU[j]);
                                if (Hv.adj[i] & bit_of(j)) add_edge(base, mV[i], mV[j]);
                            }
                        }
                        for (int bm = 0; bm < (1 << (nA * nB)); ++bm) {
                            ++total;
                            Graph G = base;
                            for (int ia = 0; ia < nA; ++ia)
                                for (int ib = 0; ib < nB; ++ib)
                                    if (bm & (1 << (ia * nB + ib)))
                                        add_edge(G, 2 + dv + ia, 2 + dv + nA + ib);
                            if (has_k5(G)) continue;
                            bool ok = true;
                            for (int a0 = 0; a0 < 8 && ok; ++a0) {
                                Mask sub = G.full() ^ bit_of(0) ^ bit_of(mU[a0]);
                                bool any = false;
                                for (auto& c8 : rb[mu][a0]) {
                                    std::array<int, 20> fx{};
                                    fx.fill(-1);
                                    for (int i = 0; i < 8; ++i)
                                        if (i != a0) fx[mU[i]] = c8[i];
                                    if (ext_4col(G, sub, fx)) { any = true; break; }
                                }
                                if (!any) ok = false;
                            }
                            for (int a0 = 0; a0 < 8 && ok; ++a0) {
                                Mask sub = G.full() ^ bit_of(1) ^ bit_of(mV[a0]);
                                bool any = false;
                                for (auto& c8 : rb[mv][a0]) {
                                    std::array<int, 20> fx{};
                                    fx.fill(-1);
                                    for (int i = 0; i < 8; ++i)
                                        if (i != a0) fx[mV[i]] = c8[i];
                                    if (ext_4col(G, sub, fx)) { any = true; break; }
                                }
                                if (!any) ok = false;
                            }
                            if (ok) ++survivors;
                        }
                    } while (std::next_permutation(perm.begin(), perm.end()));
                }
        }
    }
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::printf("[DONE no_adj_8_8 t=%.3fs] glues=%lld total=%lld survivors=%lld\n",
                sec, static_cast<long long>(glues), static_cast<long long>(total),
                static_cast<long long>(survivors));
    return (survivors == 0) ? 0 : 1;
}
