// enum19: list free(5) oriented graphs H on n = |J| + 1 + d vertices that have a vertex w of minimum
// degree d = a + b (a out-, b in-neighbours) whose non-neighbourhood H - N[w] is the given free(4)
// graph J, with at most MAXARCS arcs.  free(q): no transitive triangle and no independent q-set.
//
// Usage: enum19 JFILE a b MAXARCS [OUTFILE]
//   JFILE: one free(4) graph per line, |J| blocks of 8 hex digits, block i = out-mask of vertex i.
// Output, one graph per line: n blocks of 8 hex digits (out-masks) then the arc count.
// Vertex order: 0 = w, 1..a = N+(w), a+1..d = N-(w), then the vertices of J.
//
// Why the checks are complete.  N+(w) and N-(w) are independent (an arc inside N+(w) or N-(w)
// makes a transitive triangle with w) and every arc between them goes N+(w) -> N-(w).  For a new
// vertex u let O = its out-neighbours in J and Q = its in-neighbours in J.  A triangle
// {u, j, j'} with j, j' in J is cyclic iff O and Q are independent and no arc goes Q -> O.  For
// u in N+(w), u' in N-(w) with u -> u', a common neighbour j in J closes a triangle, which is
// cyclic iff j in Q_u and j in O_u'.  w has no neighbour in J.  The independent 5-sets are
// S u T with S an independent set of new vertices and T an independent set of J with no edge to S
// (w is adjacent to every new vertex, and w plus 4 vertices of J is impossible as alpha(J) <= 3).
// So |S| = 2 needs N_J(S) to meet every independent 3-set of J, |S| = 3 every independent
// 2-set, |S| = 4 every vertex, and |S| = 5 is impossible.  Every degree must be at least d.
// Each output graph is checked again from scratch (verify()) before it is written.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <string>
#include <vector>
#include <fstream>
#include <functional>
#include <algorithm>
#include <chrono>
using namespace std;
typedef unsigned int U;
typedef uint64_t W;

static int nJ, A_, B_, D, NT, MAXA;
static U jo[32], ji[32], ja[32];
static int eJ, degJ[32];
static vector<U> IS2, IS3;
struct Cand { U O, Q, N; int sz; W m3[8], m2[4]; U m1; };
static vector<Cand> C;
static int W3, W2, NC, WC;
static vector<W> compSame, compAB;   // NC rows of WC words
static vector<W> validA, validB;
static int sel[8], cntJ[32], cntIn[32], cntOut[32], forcedOut[8];
static long long nout = 0, nleaf = 0;
static FILE *fo;
static int pc(U x) { return __builtin_popcount(x); }
static bool indepJ(U s) { for (int i = 0; i < nJ; i++) if ((s >> i & 1) && (ja[i] & s)) return false; return true; }

static bool verify(const vector<U> &o, int n) {
    vector<U> in(n, 0), ad(n);
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (o[i] >> j & 1) {
        if (i == j || (o[j] >> i & 1)) return false;
        in[j] |= 1u << i;
    }
    for (int i = 0; i < n; i++) ad[i] = o[i] | in[i];
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if ((o[i] >> j & 1) && (o[i] & o[j])) return false;
    function<bool(int, U)> rec = [&](int k, U cand) -> bool {
        if (k == 5) return true;
        while (cand) { int v = __builtin_ctz(cand); cand &= cand - 1; if (rec(k + 1, cand & ~ad[v])) return true; }
        return false;
    };
    return !rec(0, (1u << n) - 1);
}

static bool pairOK(const Cand &x, const Cand &y) { for (int w = 0; w < W3; w++) if (x.m3[w] & y.m3[w]) return false; return true; }
static bool coverOK(const vector<int> &mem) {
    int s = (int)mem.size();
    if (s <= 1) return true;
    if (s >= 5) return false;
    if (s == 2) return pairOK(C[sel[mem[0]]], C[sel[mem[1]]]);
    if (s == 3) {
        for (int w = 0; w < W2; w++) { W t = ~0ull; for (int m : mem) t &= C[sel[m]].m2[w]; if (t) return false; }
        return true;
    }
    U t = ~0u; for (int m : mem) t &= C[sel[m]].m1; return t == 0;
}

static void emit(const vector<int> &arcAB) {
    vector<U> o(NT, 0);
    auto arc = [&](int x, int y) { o[x] |= 1u << y; };
    for (int i = 1; i <= A_; i++) arc(0, i);
    for (int i = A_ + 1; i <= D; i++) arc(i, 0);
    for (int i = 0; i < nJ; i++) for (int j = 0; j < nJ; j++) if (jo[i] >> j & 1) arc(D + 1 + i, D + 1 + j);
    for (int u = 1; u <= D; u++) {
        const Cand &c = C[sel[u]];
        for (int j = 0; j < nJ; j++) { if (c.O >> j & 1) arc(u, D + 1 + j); if (c.Q >> j & 1) arc(D + 1 + j, u); }
    }
    for (size_t k = 0; k < arcAB.size(); k += 2) arc(arcAB[k], arcAB[k + 1]);
    int na = 0; vector<int> dg(NT, 0);
    for (int i = 0; i < NT; i++) for (int j = 0; j < NT; j++) if (o[i] >> j & 1) { na++; dg[i]++; dg[j]++; }
    int mind = *min_element(dg.begin(), dg.end());
    if (na > MAXA || mind < D || dg[0] != D) return;
    if (!verify(o, NT)) { fprintf(stderr, "INTERNAL: verify failed\n"); exit(3); }
    for (int i = 0; i < NT; i++) fprintf(fo, "%08x", o[i]);
    fprintf(fo, " %d\n", na);
    nout++;
}

static void finish(int sumsz) {
    nleaf++;
    for (int j = 0; j < nJ; j++) if (degJ[j] + cntJ[j] < D) return;
    vector<pair<int, int>> freeP; vector<int> forced;
    for (int u = 1; u <= A_; u++) for (int v = A_ + 1; v <= D; v++) {
        const Cand &x = C[sel[u]], &y = C[sel[v]];
        bool allowed = ((x.N & y.N) & ~(x.Q & y.O)) == 0;
        bool needed = !pairOK(x, y);
        if (needed && !allowed) return;
        if (needed) { forced.push_back(u); forced.push_back(v); } else if (allowed) freeP.push_back({u, v});
    }
    int budget = MAXA - eJ - D - sumsz, nf = (int)forced.size() / 2, F = (int)freeP.size();
    if (nf > budget) return;
    for (long long mask = 0; mask < (1ll << F); mask++) {
        if (nf + __builtin_popcountll(mask) > budget) continue;
        vector<int> arcs = forced;
        for (int k = 0; k < F; k++) if (mask >> k & 1) { arcs.push_back(freeP[k].first); arcs.push_back(freeP[k].second); }
        U nadj[8] = {0};
        for (size_t k = 0; k < arcs.size(); k += 2) { nadj[arcs[k]] |= 1u << arcs[k + 1]; nadj[arcs[k + 1]] |= 1u << arcs[k]; }
        bool ok = true;
        for (int u = 1; u <= D && ok; u++) {
            const Cand &c = C[sel[u]]; int ab = pc(nadj[u]);
            int out = (u <= A_) ? pc(c.O) + ab : pc(c.O) + 1, in = (u <= A_) ? pc(c.Q) + 1 : pc(c.Q) + ab;
            if (out > 4 || in > 4 || out + in < D) ok = false;
        }
        for (int S = 1; S < (1 << D) && ok; S++) {
            vector<int> mem; for (int u = 1; u <= D; u++) if (S >> (u - 1) & 1) mem.push_back(u);
            bool ind = true; for (int x : mem) if (nadj[x] & (U)(S << 1)) { ind = false; break; }
            if (ind && !coverOK(mem)) ok = false;
        }
        if (ok) emit(arcs);
    }
}

// pool: candidates allowed for vertex u (already restricted to indices >= previous on this side)
static void rec(int u, int sumsz, int nforced, int defA, int defB, const vector<W> &pool) {
    if (u > D) { finish(sumsz); return; }
    int rem = D - u + 1;
    int lbA = max(0, D - 1 - B_), lbB = max(0, D - 1 - A_);
    int remA = (u <= A_) ? A_ - u + 1 : 0, remB = rem - remA;
    if (eJ + D + sumsz + nforced + remA * lbA + remB * lbB > MAXA) return;
    // the A-B arcs make up every degree shortfall: e(A,B) >= sum over A (and over B) of (D-1-sz)
    {   int fa = defA + remA * (D - 1 - lbA), fb = defB + remB * (D - 1 - lbB);
        if (eJ + D + sumsz + remA * lbA + remB * lbB + max(max(fa, fb), nforced) > MAXA) return; }
    if (sumsz + 6 * rem + 2 * A_ * B_ < D * (D - 1)) return;
    int defi = 0;
    for (int j = 0; j < nJ; j++) { int need = D - degJ[j] - cntJ[j]; if (need > rem) return; if (need > 0) defi += need; }
    if (eJ + D + sumsz + defi > MAXA) return;
    bool isA = u <= A_;
    int lo = isA ? 1 : A_ + 1;
    for (int wd = 0; wd < WC; wd++) {
        W bits = pool[wd];
        while (bits) {
            int k = wd * 64 + __builtin_ctzll(bits); bits &= bits - 1;
            const Cand &c = C[k];
            bool ok = true;
            for (int j = 0; j < nJ && ok; j++) {
                if ((c.O >> j & 1) && pc(ji[j]) + cntIn[j] + 1 > 4) ok = false;
                if ((c.Q >> j & 1) && pc(jo[j]) + cntOut[j] + 1 > 4) ok = false;
            }
            if (!ok) continue;
            int fy = 0;   // arcs x -> u forced for the out-neighbours x of w already chosen
            if (!isA) {
                for (int a = 1; a <= A_ && ok; a++) if (!pairOK(C[sel[a]], c)) { fy++; if (pc(C[sel[a]].O) + forcedOut[a] + 1 > 4) ok = false; }
                if (pc(c.Q) + fy > 4) ok = false;
                if (eJ + D + sumsz + c.sz + nforced + fy + (rem - 1) * lbB > MAXA) ok = false;
            }
            if (!ok) continue;
            sel[u] = k;
            int nside = u - lo;
            for (int S = 1; S < (1 << nside) && ok; S++) {   // subsets with >= 2 earlier members (pairs are in the pool)
                if (__builtin_popcount(S) < 2) continue;
                vector<int> mem = {u}; for (int i = 0; i < nside; i++) if (S >> i & 1) mem.push_back(lo + i);
                if (!coverOK(mem)) ok = false;
            }
            if (!ok) continue;
            vector<W> np(WC);
            if (u == A_ && u < D) {   // next is the first in-neighbour of w
                for (int x = 0; x < WC; x++) np[x] = validB[x];
                for (int a = 1; a <= A_; a++) { const W *r = &compAB[(size_t)sel[a] * WC]; for (int x = 0; x < WC; x++) np[x] &= r[x]; }
            } else {
                const W *r = &compSame[(size_t)k * WC];
                for (int x = 0; x < WC; x++) np[x] = pool[x] & r[x];
                for (int x = 0; x < wd; x++) np[x] = 0;
                np[wd] &= ~((1ull << (k % 64)) - 1);
            }
            for (int j = 0; j < nJ; j++) { if (c.N >> j & 1) cntJ[j]++; if (c.O >> j & 1) cntIn[j]++; if (c.Q >> j & 1) cntOut[j]++; }
            if (!isA) for (int a = 1; a <= A_; a++) if (!pairOK(C[sel[a]], c)) forcedOut[a]++;
            int dd = max(0, D - 1 - c.sz);
            rec(u + 1, sumsz + c.sz, nforced + fy, defA + (isA ? dd : 0), defB + (isA ? 0 : dd), np);
            if (!isA) for (int a = 1; a <= A_; a++) if (!pairOK(C[sel[a]], c)) forcedOut[a]--;
            for (int j = 0; j < nJ; j++) { if (c.N >> j & 1) cntJ[j]--; if (c.O >> j & 1) cntIn[j]--; if (c.Q >> j & 1) cntOut[j]--; }
        }
    }
}

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: enum19 JFILE a b MAXARCS [OUT]\n"); return 1; }
    A_ = atoi(argv[2]); B_ = atoi(argv[3]); MAXA = atoi(argv[4]); D = A_ + B_;
    fo = argc > 5 ? fopen(argv[5], "w") : stdout;
    ifstream in(argv[1]); string line; long long nj = 0, used = 0, maxNC = 0;
    while (getline(in, line)) {
        string h = line.substr(0, line.find(' '));
        while (!h.empty() && (h.back() == '\r' || h.back() == '\n')) h.pop_back();
        if (h.empty()) continue;
        nJ = (int)h.size() / 8; NT = nJ + 1 + D;
        if (NT > 31) { fprintf(stderr, "too many vertices\n"); return 1; }
        for (int i = 0; i < nJ; i++) { jo[i] = (U)stoul(h.substr(8 * i, 8), nullptr, 16); ji[i] = 0; }
        for (int i = 0; i < nJ; i++) for (int j = 0; j < nJ; j++) if (jo[i] >> j & 1) ji[j] |= 1u << i;
        eJ = 0; for (int i = 0; i < nJ; i++) { ja[i] = jo[i] | ji[i]; degJ[i] = pc(ja[i]); eJ += pc(jo[i]); }
        nj++;
        int defi = 0; for (int i = 0; i < nJ; i++) defi += max(0, D - degJ[i]);
        if (eJ + D + defi > MAXA) continue;
        // sum of attachment sizes S and A-B arcs e: S + 2e >= D(D-1), S + e <= MAXA - eJ - D, e <= ab
        bool feas = false;
        for (int e = 0; e <= A_ * B_; e++) if (max(D * (D - 1) - 2 * e, defi) + e <= MAXA - eJ - D) feas = true;
        if (!feas) continue;
        used++;
        auto t0 = chrono::steady_clock::now();
        IS2.clear(); IS3.clear();
        for (int i = 0; i < nJ; i++) for (int j = i + 1; j < nJ; j++) if (!(ja[i] >> j & 1)) {
            IS2.push_back((1u << i) | (1u << j));
            for (int k = j + 1; k < nJ; k++) if (!(ja[i] >> k & 1) && !(ja[j] >> k & 1)) IS3.push_back((1u << i) | (1u << j) | (1u << k));
        }
        if (IS3.size() > 512 || IS2.size() > 256) { fprintf(stderr, "too many independent sets\n"); return 1; }
        W3 = ((int)IS3.size() + 63) / 64; W2 = ((int)IS2.size() + 63) / 64;
        vector<U> ind; U full = (1u << nJ) - 1;
        for (U s = 0;; s++) { if (pc(s) <= 3 && indepJ(s)) ind.push_back(s); if (s == full) break; }
        C.clear();
        for (U O : ind) for (U Q : ind) {
            if (O & Q) continue;
            bool bad = false;
            for (int q = 0; q < nJ && !bad; q++) if ((Q >> q & 1) && (jo[q] & O)) bad = true;
            if (bad) continue;
            Cand c = {}; c.O = O; c.Q = Q; c.N = O | Q; c.sz = pc(c.N);
            for (size_t t = 0; t < IS3.size(); t++) if (!(IS3[t] & c.N)) c.m3[t / 64] |= 1ull << (t % 64);
            for (size_t t = 0; t < IS2.size(); t++) if (!(IS2[t] & c.N)) c.m2[t / 64] |= 1ull << (t % 64);
            c.m1 = full & ~c.N;
            C.push_back(c);
        }
        NC = (int)C.size(); WC = (NC + 63) / 64; maxNC = max(maxNC, (long long)NC);
        compSame.assign((size_t)NC * WC, 0); compAB.assign((size_t)NC * WC, 0);
        validA.assign(WC, 0); validB.assign(WC, 0);
        int lbA = max(0, D - 1 - B_), lbB = max(0, D - 1 - A_);
        for (int x = 0; x < NC; x++) {
            if (C[x].sz >= lbA) validA[x / 64] |= 1ull << (x % 64);
            if (C[x].sz >= lbB) validB[x / 64] |= 1ull << (x % 64);
            for (int y = 0; y < NC; y++) {
                bool p = pairOK(C[x], C[y]);
                if (p) compSame[(size_t)x * WC + y / 64] |= 1ull << (y % 64);
                bool allowed = ((C[x].N & C[y].N) & ~(C[x].Q & C[y].O)) == 0;   // x in N+(w), y in N-(w), arc x -> y
                if (p || allowed) compAB[(size_t)x * WC + y / 64] |= 1ull << (y % 64);
            }
        }
        auto t1 = chrono::steady_clock::now();
        long long lv = nleaf;
        rec(1, 0, 0, 0, 0, A_ > 0 ? validA : [&]{ return validB; }());
        auto t2 = chrono::steady_clock::now();
        if (getenv("ENUM_PROF")) fprintf(stderr, "J %lld NC %d pre %.3f search %.3f leaves %lld\n", nj, NC,
            chrono::duration<double>(t1 - t0).count(), chrono::duration<double>(t2 - t1).count(), nleaf - lv);
    }
    fprintf(stderr, "J read %lld, used %lld, max candidates %lld, leaves %lld, graphs %lld\n", nj, used, maxNC, nleaf, nout);
    if (fo != stdout) fclose(fo);
    return 0;
}
