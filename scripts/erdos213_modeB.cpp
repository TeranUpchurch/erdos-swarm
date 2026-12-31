// Erdos Problem #213 - Mode B: Arbitrary-Diameter Rational Half-Angle Tangent Search
// Fixed base points P0 = (0, 0), P1 = (1, 0) in Q(sqrt(D)) coordinates.
// Every point P = (X/Q, (B/Q)*sqrt(D)) with rational distances to P0 and P1 is
// parameterized by two reduced rational half-angle tangents t1 = u1/v1, t2 = u2/v2
// (u1, u2 != 0, same sign, gcd(|ui|, vi) = 1, vi >= 1).
// Finds maximal cliques of points with pairwise rational distances in general position
// (no 3 collinear, no 4 concyclic). A 6-clique (+ P0, P1) yields an n=8 WORLD RECORD!

#include <bits/stdc++.h>
using namespace std;

using i64 = long long;
using u64 = unsigned long long;
using i128 = __int128_t;
using u128 = __uint128_t;

static constexpr i64 MOD1 = 2305843009213693951LL; // 2^61 - 1
static constexpr i64 MOD2 = 2305843009213693921LL; // prime < 2^61

static inline i64 modp(i128 v, i64 P) {
    i64 r = (i64)(v % P);
    return r < 0 ? r + P : r;
}
static inline i64 mulp(i64 a, i64 b, i64 P) {
    return (i64)((i128)a * b % P);
}
static inline i64 addp(i64 a, i64 b, i64 P) {
    i64 r = a + b;
    return r >= P ? r - P : r;
}
static inline i64 subp(i64 a, i64 b, i64 P) {
    i64 r = a - b;
    return r < 0 ? r + P : r;
}

static inline i128 abs128(i128 x) { return x < 0 ? -x : x; }
static i128 gcd128(i128 a, i128 b) {
    a = abs128(a); b = abs128(b);
    while (b) { i128 t = a % b; a = b; b = t; }
    return a;
}

static const uint64_t QR64 = []() {
    uint64_t m = 0;
    for (int i = 0; i < 64; ++i) m |= (1ULL << ((i * i) & 63));
    return m;
}();

static inline bool is_square128(u128 n) {
    if (!((QR64 >> (n & 63)) & 1ULL)) return false;
    if (n == 0) return true;
    // Newton isqrt for u128
    u128 x = (u128)sqrtl((long double)n);
    while (x > 0 && x * x > n) --x;
    while ((x + 1) * (x + 1) <= n) ++x;
    return x * x == n;
}

struct Pt {
    i64 X, B, Q;
    // Homogeneous lift L = (X*Q, B*Q, X^2 + D*B^2, Q^2) mod MOD1 and MOD2
    i64 l1[4], l2[4];
};

static Pt make_pt(i64 X, i64 B, i64 Q, int D) {
    Pt p;
    p.X = X; p.B = B; p.Q = Q;
    i128 xq = (i128)X * Q;
    i128 bq = (i128)B * Q;
    i128 z  = (i128)X * X + (i128)D * (i128)B * B;
    i128 q2 = (i128)Q * Q;
    p.l1[0] = modp(xq, MOD1); p.l1[1] = modp(bq, MOD1); p.l1[2] = modp(z, MOD1); p.l1[3] = modp(q2, MOD1);
    p.l2[0] = modp(xq, MOD2); p.l2[1] = modp(bq, MOD2); p.l2[2] = modp(z, MOD2); p.l2[3] = modp(q2, MOD2);
    return p;
}

static bool not_collinear(const Pt& a, const Pt& b, const Pt& c) {
    // (X_b Q_a - X_a Q_b)(B_c Q_a - B_a Q_c) != (B_b Q_a - B_a Q_b)(X_c Q_a - X_a Q_c)
    // Use MOD1 and MOD2 to avoid 128-bit overflow
    auto check_mod = [&](i64 P) {
        i64 dx1 = subp(mulp(modp(b.X, P), modp(a.Q, P), P), mulp(modp(a.X, P), modp(b.Q, P), P), P);
        i64 db1 = subp(mulp(modp(b.B, P), modp(a.Q, P), P), mulp(modp(a.B, P), modp(b.Q, P), P), P);
        i64 dx2 = subp(mulp(modp(c.X, P), modp(a.Q, P), P), mulp(modp(a.X, P), modp(c.Q, P), P), P);
        i64 db2 = subp(mulp(modp(c.B, P), modp(a.Q, P), P), mulp(modp(a.B, P), modp(c.Q, P), P), P);
        return mulp(dx1, db2, P) != mulp(db1, dx2, P);
    };
    return check_mod(MOD1) || check_mod(MOD2);
}

static i64 det4_mod(const i64* r0, const i64* r1, const i64* r2, const i64* r3, i64 P) {
    auto det2 = [&](i64 a, i64 b, i64 c, i64 d) {
        return subp(mulp(a, d, P), mulp(b, c, P), P);
    };
    i64 s0 = det2(r0[0], r0[1], r1[0], r1[1]);
    i64 s1 = det2(r0[0], r0[2], r1[0], r1[2]);
    i64 s2 = det2(r0[0], r0[3], r1[0], r1[3]);
    i64 s3 = det2(r0[1], r0[2], r1[1], r1[2]);
    i64 s4 = det2(r0[1], r0[3], r1[1], r1[3]);
    i64 s5 = det2(r0[2], r0[3], r1[2], r1[3]);

    i64 c5 = det2(r2[2], r2[3], r3[2], r3[3]);
    i64 c4 = det2(r2[1], r2[3], r3[1], r3[3]);
    i64 c3 = det2(r2[1], r2[2], r3[1], r3[2]);
    i64 c2 = det2(r2[0], r2[3], r3[0], r3[3]);
    i64 c1 = det2(r2[0], r2[2], r3[0], r3[2]);
    i64 c0 = det2(r2[0], r2[1], r3[0], r3[1]);

    i64 res = mulp(s0, c5, P);
    res = subp(res, mulp(s1, c4, P), P);
    res = addp(res, mulp(s2, c3, P), P);
    res = addp(res, mulp(s3, c2, P), P);
    res = subp(res, mulp(s4, c1, P), P);
    res = addp(res, mulp(s5, c0, P), P);
    return res;
}

static bool not_concyclic(const Pt& a, const Pt& b, const Pt& c, const Pt& d) {
    return det4_mod(a.l1, b.l1, c.l1, d.l1, MOD1) != 0 ||
           det4_mod(a.l2, b.l2, c.l2, d.l2, MOD2) != 0;
}

static bool rational_dist(const Pt& a, const Pt& b, int D) {
    i128 dx = (i128)a.X * b.Q - (i128)b.X * a.Q;
    i128 db = (i128)a.B * b.Q - (i128)b.B * a.Q;
    u128 s2 = (u128)(dx * dx) + (u128)D * (u128)(db * db);
    return s2 > 0 && is_square128(s2);
}

static bool make_from_tangents(int D, int u1, int v1, int u2, int v2, i64 Q_max, Pt& out) {
    i128 a1 = 2 * (i128)u1 * v1;
    i128 b1 = (i128)v1 * v1 - (i128)D * (i128)u1 * u1;
    i128 a2 = 2 * (i128)u2 * v2;
    i128 b2 = (i128)v2 * v2 - (i128)D * (i128)u2 * u2;
    i128 Q = a1 * b2 + a2 * b1;
    if (Q == 0) return false;
    i128 X = a2 * b1;
    i128 B = a1 * a2;
    if (Q < 0) { Q = -Q; X = -X; B = -B; }
    i128 g = gcd128(gcd128(X, B), Q);
    X /= g; B /= g; Q /= g;
    if (Q > Q_max) return false;
    if (abs128(X) > 10 * Q || abs128(B) > 10 * Q) return false;
    out = make_pt((i64)X, (i64)B, (i64)Q, D);
    return true;
}

static void self_test() {
    // Verify KK08 P3 (t1=1/168, t2=1/104) and P5 (t1=1/66, t2=2/429) for D=2002
    Pt p3, p5;
    bool ok1 = make_from_tangents(2002, 1, 168, 1, 104, 1000000000LL, p3);
    bool ok2 = make_from_tangents(2002, 1, 66, 2, 429, 1000000000LL, p5);
    bool ok3 = ok1 && ok2 && rational_dist(p3, p5, 2002);
    cout << "SELF-TEST MODE B KK08 P3-P5: " << (ok3 ? "PASS" : "FAIL")
         << " P3=(" << p3.X << "," << p3.B << ")/" << p3.Q
         << " P5=(" << p5.X << "," << p5.B << ")/" << p5.Q << endl;
    if (!ok3) exit(1);
}

int main(int argc, char** argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);

    if (argc < 2) {
        cerr << "Usage: erdos213_modeB <D> [u_max] [v_max] [Q_max] [max_pts]\n";
        return 1;
    }
    int D = atoi(argv[1]);
    int u_max = argc > 2 ? atoi(argv[2]) : 12;
    int v_max = argc > 3 ? atoi(argv[3]) : 350;
    i64 Q_max = argc > 4 ? atoll(argv[4]) : 500000LL;
    int max_pts = argc > 5 ? atoi(argv[5]) : 45000;

    if (D == 2002) self_test();

    // Generate reduced positive fractions u/v with 1 <= u <= u_max, 1 <= v <= v_max
    // Keep only fractions whose slope denominator |v^2 - D u^2| is reasonably small or smooth
    struct Frac { int u, v; i64 a, b; };
    vector<Frac> fracs;
    for (int u = 1; u <= u_max; ++u) {
        for (int v = 1; v <= v_max; ++v) {
            if (std::gcd(u, v) != 1) continue;
            i64 a = 2LL * u * v;
            i64 b = (i64)v * v - (i64)D * u * u;
            fracs.push_back({u, v, a, b});
        }
    }
    cout << "[D=" << D << "] fracs=" << fracs.size() << " Q_max=" << Q_max << endl;

    // Generate upper-half-plane points (B > 0) and mirror to lower-half-plane (B < 0)
    vector<Pt> pts;
    pts.reserve(max_pts);
    for (size_t i = 0; i < fracs.size() && (int)pts.size() < max_pts / 2; ++i) {
        const auto& f1 = fracs[i];
        for (size_t j = 0; j < fracs.size() && (int)pts.size() < max_pts / 2; ++j) {
            const auto& f2 = fracs[j];
            i128 Q = (i128)f1.a * f2.b + (i128)f2.a * f1.b;
            if (Q == 0) continue;
            i128 X = (i128)f2.a * f1.b;
            i128 B = (i128)f1.a * f2.a;
            if (Q < 0) { Q = -Q; X = -X; B = -B; }
            if (B == 0) continue;
            i128 g = gcd128(gcd128(X, B), Q);
            X /= g; B /= g; Q /= g;
            if (Q > Q_max) continue;
            if (abs128(X) > 6 * Q || abs128(B) > 6 * Q) continue;
            pts.push_back(make_pt((i64)X, (i64)B, (i64)Q, D));
        }
    }

    // Deduplicate
    sort(pts.begin(), pts.end(), [](const Pt& a, const Pt& b) {
        if (a.Q != b.Q) return a.Q < b.Q;
        if (a.X != b.X) return a.X < b.X;
        return a.B < b.B;
    });
    pts.erase(unique(pts.begin(), pts.end(), [](const Pt& a, const Pt& b) {
        return a.X == b.X && a.B == b.B && a.Q == b.Q;
    }), pts.end());

    // Add reflections (X, -B, Q) for full plane search!
    size_t half = pts.size();
    pts.reserve(half * 2);
    for (size_t i = 0; i < half; ++i) {
        pts.push_back(make_pt(pts[i].X, -pts[i].B, pts[i].Q, D));
    }
    int m = (int)pts.size();
    cout << "[D=" << D << "] unique_pts=" << m << endl;
    if (m < 5) return 0;

    Pt pt0 = make_pt(0, 0, 1, D);
    Pt pt1 = make_pt(1, 0, 1, D);

    // Build adjacency list
    vector<vector<int>> adj(m);
    for (int i = 0; i < m; ++i) {
        for (int j = i + 1; j < m; ++j) {
            if (!rational_dist(pts[i], pts[j], D)) continue;
            if (!not_collinear(pt0, pts[i], pts[j])) continue;
            if (!not_collinear(pt1, pts[i], pts[j])) continue;
            if (!not_concyclic(pt0, pt1, pts[i], pts[j])) continue;
            adj[i].push_back(j);
            adj[j].push_back(i);
        }
    }

    // 4-core pruning (need 5-clique for n=7, 6-clique for n=8)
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
    int K = (int)idx.size();
    cout << "[D=" << D << "] 4-core=" << K << endl;
    if (K < 5) return 0;

    vector<int> rev(m, -1);
    for (int i = 0; i < K; ++i) rev[idx[i]] = i;
    vector<vector<int>> g(K);
    for (int i = 0; i < K; ++i) {
        for (int j : adj[idx[i]]) if (rev[j] != -1) g[i].push_back(rev[j]);
        sort(g[i].begin(), g[i].end());
    }

    int best_n = 0, reported7 = 0;
    vector<int> cur;
    auto t0 = chrono::steady_clock::now();

    auto gp_ok = [&](int v) -> bool {
        const Pt& pv = pts[idx[v]];
        int cs = (int)cur.size();
        for (int a = 0; a < cs; ++a)
            for (int b = a + 1; b < cs; ++b)
                if (!not_collinear(pts[idx[cur[a]]], pts[idx[cur[b]]], pv)) return false;
        for (int a = 0; a < cs; ++a) {
            for (int b = a + 1; b < cs; ++b) {
                if (!not_concyclic(pt0, pts[idx[cur[a]]], pts[idx[cur[b]]], pv)) return false;
                if (!not_concyclic(pt1, pts[idx[cur[a]]], pts[idx[cur[b]]], pv)) return false;
                for (int d = b + 1; d < cs; ++d)
                    if (!not_concyclic(pts[idx[cur[a]]], pts[idx[cur[b]]], pts[idx[cur[d]]], pv)) return false;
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
            if (n_tot >= 8 || (n_tot == 7 && reported7 < 5)) {
                if (n_tot == 7) ++reported7;
                cout << (n_tot >= 8 ? ">>> WORLD RECORD n=" : ">>> HEPTAGON n=")
                     << n_tot << " D=" << D << " pts:";
                for (int u : cur) {
                    const auto& p = pts[idx[u]];
                    cout << " (" << p.X << "," << p.B << ")/" << p.Q;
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

    double elapsed = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "[D=" << D << "] DONE best_n=" << best_n << " elapsed=" << elapsed << "s" << endl;
    return 0;
}
