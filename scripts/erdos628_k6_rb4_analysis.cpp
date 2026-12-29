// erdos628_k6_rb4_analysis.cpp — 100% n-INDEPENDENT certificate for k = 6 double-critical graphs:
//   • Both H_8 (deg(u) = 8) graphs (m=1, m=2) have UNIQUE 3-colorings, max|N_H(b)| = 5 (=> δ(B) >= 3).
//   • Combined with no_adj_8_8 & no_adj_8_9: deg(u) = 8 => n >= 18 (kills n = 16, 17 at δ = 8!).
//   • Of 67 unique H_9 (deg(u) = 9) graphs: 14 killed for ALL n (rb4 == 0), 57/67 have unique 3-col,
//     45/53 surviving have max|N_H(b)| = 5 (=> δ(B) >= 4), leaving only 16/53 LP-feasible on n = 16!
//
// Compile: g++ -O3 -std=c++20 -march=native -Wall -Wextra -Wshadow scripts/erdos628_k6_rb4_analysis.cpp -o erdos628_k6_rb4_analysis

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <tuple>
#include <vector>

namespace {

using Mask = uint32_t;
inline Mask bit_of(int i) { return Mask(1) << i; }
struct Graph {
    int n = 0;
    std::array<Mask, 12> adj{};
    Mask full() const { return (Mask(1) << n) - 1; }
    int deg(int v) const { return std::popcount(adj[v]); }
};
inline void add_edge(Graph& g, int u, int v) { g.adj[u] |= bit_of(v); g.adj[v] |= bit_of(u); }

bool has_k4(const Graph& H, Mask cand) {
    while (cand) {
        if (std::popcount(cand) < 4) return false;
        int v = std::countr_zero(cand); cand &= cand - 1;
        Mask n1 = cand & H.adj[v];
        while (n1) {
            int u = std::countr_zero(n1); n1 &= n1 - 1;
            Mask n2 = n1 & H.adj[u];
            while (n2) { int w = std::countr_zero(n2); n2 &= n2 - 1; if (n2 & H.adj[w]) return true; }
        }
    }
    return false;
}
bool nns_strict(const Graph& H) {
    for (int x = 0; x < H.n; ++x)
        for (int y = 0; y < H.n; ++y)
            if (x != y && (H.adj[x] & ~H.adj[y]) == 0) return false;
    return true;
}
int count_3cols(const Graph& H) {
    int cnt = 0, n = H.n;
    std::array<int, 12> col{}; col.fill(-1);
    auto bt = [&](auto&& self, int v, int mu) -> void {
        if (v == n) { ++cnt; return; }
        uint32_t used = 0;
        for (Mask m = H.adj[v]; m; m &= m - 1) { int w = std::countr_zero(m); if (col[w] >= 0) used |= (1u << col[w]); }
        for (int c = 0; c <= std::min(2, mu + 1); ++c) {
            if (used & (1u << c)) continue;
            col[v] = c; self(self, v + 1, std::max(mu, c)); col[v] = -1;
        }
    };
    bt(bt, 0, -1); return cnt;
}
std::vector<std::array<int, 9>> get_rb4(const Graph& H, int a0) {
    std::vector<std::array<int, 9>> out;
    std::array<int, 9> col{}; col.fill(-1);
    Mask na = H.adj[a0]; int n = H.n;
    auto bt = [&](auto&& self, int v, int mu) -> void {
        if (v == n) {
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

} // namespace

int main() {
    bool ok_all = true;
    for (int mode : {1, 2}) {
        Graph H; H.n = 8;
        static constexpr int part[8] = {0, 0, 0, 1, 1, 1, 2, 2};
        for (int i = 0; i < 8; ++i)
            for (int j = i + 1; j < 8; ++j)
                if (part[i] != part[j]) add_edge(H, i, j);
        auto rem = [&](int u, int v) { H.adj[u] &= ~bit_of(v); H.adj[v] &= ~bit_of(u); };
        if (mode == 1) { rem(0, 3); rem(1, 6); rem(2, 7); rem(4, 6); rem(5, 7); }
        else           { rem(0, 3); rem(1, 4); rem(2, 6); rem(5, 7); }
        int c3 = count_3cols(H);
        std::vector<std::array<int, 9>> rbs[8];
        for (int a = 0; a < 8; ++a) rbs[a] = get_rb4(H, a);
        int max_sz = 0, max_w122 = 0, max_sz5_hit67 = 0;
        static constexpr int w122[8] = {1, 2, 2, 1, 2, 2, 0, 0};
        for (Mask mk = 0; mk < 256u; ++mk) {
            if (has_k4(H, mk)) continue;
            bool ok = true;
            for (int u = 0; u < 8; ++u) if ((H.adj[u] & ~mk) == 0) { ok = false; break; }
            if (!ok) continue;
            for (int a0 = 0; a0 < 8 && ok; ++a0) {
                bool any = false;
                for (auto& c : rbs[a0]) {
                    uint32_t seen = 0;
                    for (Mask t = mk & ~bit_of(a0); t; t &= t - 1) seen |= (1u << c[std::countr_zero(t)]);
                    if (seen != 15u) { any = true; break; }
                }
                if (!any) ok = false;
            }
            if (!ok) continue;
            int sz = std::popcount(mk);
            max_sz = std::max(max_sz, sz);
            int vw = 0; for (int i = 0; i < 8; ++i) if (mk & bit_of(i)) vw += w122[i];
            max_w122 = std::max(max_w122, vw);
            if (sz == 5) max_sz5_hit67 = std::max(max_sz5_hit67, std::popcount(mk & 0xC0u));
        }
        std::printf("[H8 m=%d] num_3cols=%d max|N_H(b)|=%d max_w122=%d max_sz5_hit67=%d\n",
                    mode, c3, max_sz, max_w122, max_sz5_hit67);
        if (c3 != 1 || max_sz != 5) ok_all = false;
        if (mode == 1 && max_w122 != 6) ok_all = false;
        if (mode == 2 && max_sz5_hit67 != 0) ok_all = false;
    }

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
                if (has_k4(H, H.full()) || !nns_strict(H)) return;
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
    int killed = 0, u3 = 0, max5 = 0, n16_alive = 0;
    for (auto& hi : uniq) {
        if (count_3cols(hi.g) == 1) ++u3;
        std::vector<std::array<int, 9>> rbs[9];
        bool alive = true;
        for (int a = 0; a < 9; ++a) { rbs[a] = get_rb4(hi.g, a); if (rbs[a].empty()) { alive = false; break; } }
        if (!alive) { ++killed; continue; }
        int need_sum = 0; for (int u = 0; u < 9; ++u) need_sum += std::max(0, 8 - hi.g.deg(u));
        int mx = 0;
        for (Mask mk = 0; mk < 512u; ++mk) {
            if (has_k4(hi.g, mk)) continue;
            bool ok = true;
            for (int u = 0; u < 9; ++u) if ((hi.g.adj[u] & ~mk) == 0) { ok = false; break; }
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
            if (ok) mx = std::max(mx, std::popcount(mk));
        }
        if (mx <= 5) ++max5;
        if (6 * mx >= need_sum) ++n16_alive;
    }
    std::printf("[DONE H9] total=%zu killed_rb4=%d unique_3col=%d max5_of_alive=%d n16_lp_alive=%d\n",
                uniq.size(), killed, u3, max5, n16_alive);
    if (uniq.size() != 67 || killed != 14 || u3 != 57 || max5 != 45 || n16_alive != 16) ok_all = false;
    return ok_all ? 0 : 1;
}
