#include <bits/stdc++.h>
using namespace std;

using i64 = long long;
using u64 = unsigned long long;
using i128 = __int128_t;
using u128 = __uint128_t;

static inline u64 isqrt128(u128 n) {
    if (n == 0) return 0;
    long double d = sqrt((long double)n);
    u64 x = (u64)d;
    while ((u128)(x + 1) * (u128)(x + 1) <= n) ++x;
    while ((u128)x * (u128)x > n) --x;
    return x;
}

static inline bool is_square128(u128 n, u64 &root) {
    // Fast mod-64 QR filter (only 12 residues mod 64 are squares!)
    static const uint64_t QR64 = 0x0202021202030213ULL;
    if (!((QR64 >> (uint64_t(n) & 63)) & 1ULL)) return false;
    u64 r = isqrt128(n);
    if ((u128)r * (u128)r == n) { root = r; return true; }
    return false;
}

// Squarefree part via smallest prime factor table
static const int SPF_MAX = 200005;
static int spf[SPF_MAX];
static void init_spf() {
    for (int i = 2; i < SPF_MAX; ++i) if (!spf[i]) {
        for (int j = i; j < SPF_MAX; j += i) if (!spf[j]) spf[j] = i;
    }
}

static inline int sqfree_int(int x) {
    int res = 1;
    while (x > 1) {
        int p = spf[x], c = 0;
        while (x % p == 0) { x /= p; c ^= 1; }
        if (c) res *= p;
    }
    return res;
}

static inline i64 sqfree_prod(int a, int b) {
    // sqfree(a * b) where a, b < SPF_MAX
    int sa = sqfree_int(a), sb = sqfree_int(b);
    int g = std::gcd(sa, sb);
    return (i64)(sa / g) * (i64)(sb / g);
}

static inline i64 sqfree_comb(i64 A, int B) {
    // sqfree(A * B) where A is squarefree, B is squarefree
    i64 g = std::gcd(A, (i64)B);
    return (A / g) * ((i64)B / g);
}

struct Pt {
    i64 X, B;   // x = X / (2c), y = B / (2c) * sqrt(D)
    int r1, r2;
    i64 Zmod1, Zmod2; // (X^2 + D*B^2) mod P1, P2
};

static const i64 P1 = 1000000007LL;
static const i64 P2 = 1000000009LL;

static inline i64 modp(i128 v, i64 P) {
    i64 r = (i64)(v % P);
    return r < 0 ? r + P : r;
}

static inline bool not_collinear(const Pt& a, const Pt& b, const Pt& c) {
    i128 dx1 = (i128)b.X - a.X, db1 = (i128)b.B - a.B;
    i128 dx2 = (i128)c.X - a.X, db2 = (i128)c.B - a.B;
    return dx1 * db2 != db1 * dx2;
}

static inline bool not_concyclic_mod(const Pt& a, const Pt& b, const Pt& c, const Pt& d, i64 P) {
    i64 x1 = modp((i128)b.X - a.X, P), y1 = modp((i128)b.B - a.B, P), z1 = (b.Zmod1 - a.Zmod1 + P) % P;
    i64 x2 = modp((i128)c.X - a.X, P), y2 = modp((i128)c.B - a.B, P), z2 = (c.Zmod1 - a.Zmod1 + P) % P;
    i64 x3 = modp((i128)d.X - a.X, P), y3 = modp((i128)d.B - a.B, P), z3 = (d.Zmod1 - a.Zmod1 + P) % P;
    if (P == P2) {
        z1 = (b.Zmod2 - a.Zmod2 + P) % P;
        z2 = (c.Zmod2 - a.Zmod2 + P) % P;
        z3 = (d.Zmod2 - a.Zmod2 + P) % P;
    }
    i128 det = (i128)x1 * ((i128)y2 * z3 - (i128)y3 * z2)
             - (i128)y1 * ((i128)x2 * z3 - (i128)x3 * z2)
             + (i128)z1 * ((i128)x2 * y3 - (i128)x3 * y2);
    return (det % P) != 0;
}

static inline bool not_concyclic(const Pt& a, const Pt& b, const Pt& c, const Pt& d) {
    return not_concyclic_mod(a, b, c, d, P1) || not_concyclic_mod(a, b, c, d, P2);
}

// Generate all candidate points for fixed (D, c) with r1, r2 <= c
static vector<Pt> generate_candidates(int D, int c) {
    vector<Pt> pts;
    u128 c2 = (u128)c * (u128)c;
    i64 two_c2 = 2LL * (i64)c * (i64)c;
    // Track (X, B) uniqueness
    auto add_pt = [&](i64 X, i64 W, int r1, int r2) {
        if (W <= 0) return; // y = 0 would be collinear with P0, P1!
        for (int sgn : {1, -1}) {
            i64 B = sgn * W;
            i128 Z = (i128)X * X + (i128)D * (i128)B * B;
            pts.push_back({X, B, r1, r2, modp(Z, P1), modp(Z, P2)});
        }
    };

    for (int a3 = 1; a3 <= c; ++a3) {
        int a4 = 2 * c - a3;
        i64 d0 = sqfree_prod(a3, a4);
        i64 Dp = sqfree_comb(d0, D);
        if (Dp > 3LL * (i64)c * (i64)c) continue;

        auto emit_U = [&](u64 U) {
            if (U <= (u64)c || U > 2ULL * (u64)c) return;
            if (((U + (u64)a3 + (u64)c) & 1ULL) != 0) return;
            i64 r1 = ((i64)U + a3 - c) / 2;
            i64 r2 = ((i64)U - a3 + c) / 2;
            if (r1 <= 0 || r2 <= 0 || r1 > c || r2 > c) return;
            i64 X = (i64)c * c + r1 * r1 - r2 * r2;
            i128 heron = 4 * (i128)c * c * r1 * r1 - (i128)X * X;
            if (heron <= 0 || heron % D != 0) return;
            u64 W = 0;
            if (!is_square128((u128)(heron / D), W)) return;
            add_pt(X, (i64)W, (int)r1, (int)r2);
            if (a3 < c) {
                add_pt(two_c2 - X, (i64)W, (int)r2, (int)r1);
            }
        };

        if (Dp == 1) {
            // (U - z)(U + z) = c^2: enumerate divisors u of c^2 with u < c
            // Factor c via spf
            vector<pair<int,int>> fac;
            int tmp = c;
            while (tmp > 1) {
                int p = spf[tmp], e = 0;
                while (tmp % p == 0) { tmp /= p; ++e; }
                fac.push_back({p, 2 * e});
            }
            vector<u64> divs = {1};
            for (auto [p, e] : fac) {
                size_t sz = divs.size();
                u64 pe = 1;
                for (int k = 1; k <= e; ++k) {
                    pe *= (u64)p;
                    for (size_t i = 0; i < sz; ++i) {
                        u128 v = (u128)divs[i] * pe;
                        if (v < (u128)c) divs.push_back((u64)v);
                    }
                }
            }
            for (u64 u : divs) {
                u64 v = (u64)(c2 / u);
                if (((u ^ v) & 1ULL) == 0) {
                    u64 U = (u + v) / 2;
                    emit_U(U);
                }
            }
        } else {
            // U^2 - Dp * z^2 = c^2 with c < U <= 2c => z <= sqrt(3*c^2 / Dp)
            u64 z_max = isqrt128((3 * c2) / (u128)Dp);
            // If z_max is small, direct scan is blazing fast
            if (z_max <= 40000) {
                for (u64 z = 1; z <= z_max; ++z) {
                    u128 rhs = c2 + (u128)Dp * (u128)z * (u128)z;
                    u64 U = 0;
                    if (is_square128(rhs, U)) emit_U(U);
                }
            }
        }
    }
    // Deduplicate by (X, B)
    sort(pts.begin(), pts.end(), [](const Pt& a, const Pt& b) {
        return a.X != b.X ? a.X < b.X : a.B < b.B;
    });
    pts.erase(unique(pts.begin(), pts.end(), [](const Pt& a, const Pt& b) {
        return a.X == b.X && a.B == b.B;
    }), pts.end());
    return pts;
}

static int search_pair(int D, int c, bool verbose = false) {
    auto pts = generate_candidates(D, c);
    int m = (int)pts.size();
    if (m < 5) return 0;

    Pt pt0 = {0, 0, 0, 0, 0, 0};
    i64 two_c2 = 2LL * (i64)c * (i64)c;
    i128 Z1 = (i128)two_c2 * two_c2;
    Pt pt1 = {two_c2, 0, c, 0, modp(Z1, P1), modp(Z1, P2)};

    u128 max_s2 = (u128)two_c2 * (u128)two_c2;
    u64 two_c = 2ULL * (u64)c;

    // Build adjacency list (only pairs with exact integer distance <= c, non-collinear with P0/P1, non-concyclic with P0/P1)
    vector<vector<int>> adj(m);
    for (int i = 0; i < m; ++i) {
        for (int j = i + 1; j < m; ++j) {
            i128 dx = (i128)pts[i].X - pts[j].X;
            i128 db = (i128)pts[i].B - pts[j].B;
            u128 s2 = (u128)(dx * dx) + (u128)D * (u128)(db * db);
            if (s2 == 0 || s2 > max_s2) continue;
            u64 d = 0;
            if (!is_square128(s2, d)) continue;
            if (d % two_c != 0) continue;
            // General position with pt0 and pt1!
            if (!not_collinear(pt0, pts[i], pts[j])) continue;
            if (!not_collinear(pt1, pts[i], pts[j])) continue;
            if (!not_concyclic(pt0, pt1, pts[i], pts[j])) continue;
            adj[i].push_back(j);
            adj[j].push_back(i);
        }
    }

    // Prune vertices of degree < 4 (need 5-clique for n=7, 6-clique for n=8)
    vector<int> alive(m, 1);
    bool changed = true;
    while (changed) {
        changed = false;
        for (int i = 0; i < m; ++i) {
            if (!alive[i]) continue;
            int deg = 0;
            for (int j : adj[i]) if (alive[j]) ++deg;
            if (deg < 4) { alive[i] = 0; changed = true; }
        }
    }
    vector<int> idx;
    for (int i = 0; i < m; ++i) if (alive[i]) idx.push_back(i);
    if ((int)idx.size() < 5) return 0;

    // Compact adjacency bitsets/lists
    int K = (int)idx.size();
    vector<int> rev(m, -1);
    for (int i = 0; i < K; ++i) rev[idx[i]] = i;
    vector<vector<int>> g(K);
    for (int i = 0; i < K; ++i) {
        for (int j : adj[idx[i]]) if (rev[j] != -1) g[i].push_back(rev[j]);
        sort(g[i].begin(), g[i].end());
    }

    int best_n = 0;
    vector<int> cur;
    int reported7 = 0;

    auto gp_ok = [&](int v) -> bool {
        const Pt& pv = pts[idx[v]];
        int cs = (int)cur.size();
        // Check non-collinear with every pair in cur
        for (int a = 0; a < cs; ++a)
            for (int b = a + 1; b < cs; ++b)
                if (!not_collinear(pts[idx[cur[a]]], pts[idx[cur[b]]], pv)) return false;
        // Check non-concyclic with (pt0, cur[a], cur[b]), (pt1, cur[a], cur[b]), and (cur[a], cur[b], cur[d])
        for (int a = 0; a < cs; ++a) {
            for (int b = a + 1; b < cs; ++b) {
                if (!not_concyclic(pt0, pts[idx[cur[a]]], pts[idx[cur[b]]], pv)) return false;
                if (!not_concyclic(pt1, pts[idx[cur[a]]], pts[idx[cur[b]]], pv)) return false;
                for (int d = b + 1; d < cs; ++d) {
                    if (!not_concyclic(pts[idx[cur[a]]], pts[idx[cur[b]]], pts[idx[cur[d]]], pv)) return false;
                }
            }
        }
        return true;
    };

    function<void(vector<int>&)> dfs = [&](vector<int>& cand) {
        int cs = (int)cur.size();
        if (cs + (int)cand.size() < 5) return;
        if (cs >= 5) {
            int n_tot = cs + 2;
            if (n_tot > best_n) best_n = n_tot;
            if (n_tot >= 8 || (n_tot == 7 && reported7 < 3)) {
                if (n_tot == 7) ++reported7;
                cout << (n_tot >= 8 ? ">>> WORLD RECORD n=" : ">>> HEPTAGON n=")
                     << n_tot << " D=" << D << " c=" << c << " q=" << (2 * c) << " pts:";
                for (int u : cur) {
                    cout << " (" << pts[idx[u]].X << "," << pts[idx[u]].B << ")";
                }
                cout << endl;
            }
        }
        for (size_t i = 0; i < cand.size(); ++i) {
            int v = cand[i];
            if (cs + (int)(cand.size() - i) < 5) break;
            if (!gp_ok(v)) continue;
            cur.push_back(v);
            vector<int> nxt;
            for (size_t j = i + 1; j < cand.size(); ++j) {
                int w = cand[j];
                if (binary_search(g[v].begin(), g[v].end(), w)) nxt.push_back(w);
            }
            dfs(nxt);
            cur.pop_back();
        }
    };

    vector<int> all_v(K);
    iota(all_v.begin(), all_v.end(), 0);
    dfs(all_v);
    if (verbose) cout << "[verbose] D=" << D << " c=" << c << " raw_pts=" << m << " core4=" << K << " best_n=" << best_n << endl;
    return best_n;
}

int main(int argc, char** argv) {
    init_spf();
    int shard = (argc > 1) ? atoi(argv[1]) : 0;
    int num_shards = (argc > 2) ? atoi(argv[2]) : 20;

    // 20 smooth squarefree characteristics D (3-4 small prime factors)
    static const int D_LIST[20] = {
        2002, 210, 330, 390, 462,
        510, 546, 570, 690, 714,
        770, 798, 858, 910, 930,
        966, 1001, 1155, 1365, 2310
    };

    int D = D_LIST[shard % 20];
    cout << "Shard " << shard << "/" << num_shards << ": D=" << D << endl;

    // Built-in self-test on shard 0: must recover Kreisel-Kurz 2008 n=7 at D=2002, c=22270!
    if (shard == 0) {
        int r = search_pair(2002, 22270, true);
        cout << "SELF-TEST KK08 (D=2002, c=22270): best_n=" << r << (r >= 7 ? " PASS" : " FAIL") << endl;
    }

    // Factor D to prioritize c divisible by small primes of D (or even)
    vector<int> dprimes;
    int tmp = D;
    for (int p = 2; p * p <= tmp; ++p) if (tmp % p == 0) {
        dprimes.push_back(p);
        while (tmp % p == 0) tmp /= p;
    }
    if (tmp > 1) dprimes.push_back(tmp);

    // Sweep c up to 35000 where c is even (or divisible by a prime of D)
    int best_overall = 0;
    int tested = 0;
    auto t0 = chrono::steady_clock::now();
    for (int c = 10; c <= 35000; ++c) {
        // Prioritize even c or c sharing a prime factor with D
        bool good_c = (c % 2 == 0);
        if (!good_c) {
            for (int p : dprimes) if (c % p == 0) { good_c = true; break; }
        }
        if (!good_c) continue;
        // Time budget guard (25 min max so artifact always uploads cleanly!)
        if ((tested & 63) == 0) {
            auto elapsed = chrono::duration_cast<chrono::seconds>(chrono::steady_clock::now() - t0).count();
            if (elapsed > 1500) {
                cout << "Time budget reached at c=" << c << " (tested=" << tested << ")" << endl;
                break;
            }
        }
        int r = search_pair(D, c, false);
        if (r > best_overall) {
            best_overall = r;
            cout << "New best for D=" << D << ": n=" << r << " at c=" << c << endl;
        }
        ++tested;
    }
    cout << "Shard " << shard << " (D=" << D << ") DONE. tested=" << tested << " best_n=" << best_overall << endl;
    return 0;
}
