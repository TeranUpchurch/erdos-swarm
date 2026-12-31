// Erdos Problem #686 - Prime-Gap (Composite-Run) Exact Search up to m = 2e9
// Theorem: If F_k(m) = N * F_k(n) with m >= n + k and m >= N, then [m+1, m+k]
// contains NO prime number (any prime p in [m+1, m+k] satisfies p > N and p > n+k,
// so p divides LHS but cannot divide RHS).
// Therefore, we only need to test m inside composite runs (prime gaps >= k + 1)!
// Uses segmented Sieve of Eratosthenes + O(1) v_2/v_3/v_5 + lgamma + GMP exact check.

#include <bits/stdc++.h>
#include <gmp.h>
using namespace std;

using i64 = long long;
using u64 = unsigned long long;

static inline u64 vp_fact(u64 x, u64 p) {
    u64 s = 0;
    while (x >= p) { x /= p; s += x; }
    return s;
}
static inline u64 vp_seg(u64 a, u64 k, u64 p) {
    return vp_fact(a + k, p) - vp_fact(a, p);
}

static bool exact_check_gmp(u64 m, u64 n, u64 k, u64 N) {
    mpz_t lhs, rhs, tmp;
    mpz_init_set_ui(lhs, 1);
    mpz_init_set_ui(rhs, N);
    mpz_init(tmp);
    for (u64 i = 1; i <= k; ++i) {
        mpz_mul_ui(lhs, lhs, m + i);
        mpz_mul_ui(rhs, rhs, n + i);
    }
    bool eq = (mpz_cmp(lhs, rhs) == 0);
    mpz_clear(lhs); mpz_clear(rhs); mpz_clear(tmp);
    return eq;
}

static void test_candidate(u64 m, u64 k, u64 N, u64 v2N, u64 v3N, u64 v5N,
                           double logN, u64& tested, u64& hits) {
    // Estimate n from F_k(m) / N = F_k(n) => m + (k+1)/2 ≈ N^(1/k) * (n + (k+1)/2)
    double half = 0.5 * (double)(k + 1);
    double n_est = ((double)m + half) * exp(-logN / (double)k) - half;
    if (n_est < -1.0) return;
    u64 n0 = n_est < 1.0 ? 0 : (u64)llround(n_est);
    u64 lo = (n0 > 2) ? n0 - 2 : 0;
    u64 hi = n0 + 2;
    if (m < hi + k) {
        if (m < k) return;
        hi = min(hi, m - k);
    }
    u64 v2m = vp_seg(m, k, 2);
    u64 v3m = vp_seg(m, k, 3);
    u64 v5m = vp_seg(m, k, 5);
    double log_lhs = lgamma((double)(m + k + 1)) - lgamma((double)(m + 1));

    for (u64 n = lo; n <= hi; ++n) {
        if (m < n + k) continue;
        ++tested;
        if (v2m != v2N + vp_seg(n, k, 2)) continue;
        if (v3m != v3N + vp_seg(n, k, 3)) continue;
        if (v5m != v5N + vp_seg(n, k, 5)) continue;
        double log_rhs = logN + lgamma((double)(n + k + 1)) - lgamma((double)(n + 1));
        if (fabs(log_lhs - log_rhs) > 1e-6) continue;
        if (exact_check_gmp(m, n, k, N)) {
            ++hits;
            cout << ">>> HIT! N=" << N << " k=" << k << " n=" << n << " m=" << m << endl;
        }
    }
}

int main(int argc, char** argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);

    if (argc < 3) {
        cerr << "Usage: erdos686_odd_search <L> <R> [k_max]\n";
        return 1;
    }
    u64 L = stoull(argv[1]);
    u64 R = stoull(argv[2]);
    u64 k_max = argc > 3 ? stoull(argv[3]) : 200;

    // Built-in self-test: N=9, k=3, n=11, m=25 and N=16, k=3, n=4, m=13
    if (!exact_check_gmp(25, 11, 3, 9) || !exact_check_gmp(13, 4, 3, 16)) {
        cerr << "SELF-TEST FAILED\n";
        return 1;
    }
    cout << "SELF-TEST PASS (N=9 k=3 n=11 m=25; N=16 k=3 n=4 m=13)" << endl;

    const u64 Ns[] = {4, 25, 49, 64, 81};
    u64 v2Ns[5], v3Ns[5], v5Ns[5];
    double logNs[5];
    for (int idx = 0; idx < 5; ++idx) {
        u64 t = Ns[idx];
        v2Ns[idx] = v3Ns[idx] = v5Ns[idx] = 0;
        while (t % 2 == 0) { ++v2Ns[idx]; t /= 2; }
        while (t % 3 == 0) { ++v3Ns[idx]; t /= 3; }
        while (t % 5 == 0) { ++v5Ns[idx]; t /= 5; }
        logNs[idx] = log((double)Ns[idx]);
    }

    // Small primes up to sqrt(R + 1000)
    u64 lim = (u64)sqrtl((long double)(R + 2000)) + 10;
    vector<uint8_t> is_comp(lim + 1, 0);
    vector<u64> small_primes;
    for (u64 i = 2; i <= lim; ++i) {
        if (!is_comp[i]) {
            small_primes.push_back(i);
            for (u64 j = i * i; j <= lim; j += i) is_comp[j] = 1;
        }
    }

    const u64 SEG = 1 << 21; // 2M per segment
    vector<uint8_t> seg(SEG);
    u64 prev_p = (L > 2) ? (L - 1) : 2;
    bool have_prev = false;
    u64 gaps_checked = 0, tested = 0, hits = 0;
    auto t0 = chrono::steady_clock::now();

    u64 start = max<u64>(L, 100);
    // Start slightly before L to catch the prime immediately preceding L
    u64 seg_lo_init = (start > 2000) ? (start - 2000) : 2;

    for (u64 lo = seg_lo_init; lo <= R + 500; lo += SEG) {
        u64 hi = min(lo + SEG - 1, R + 500);
        u64 len = hi - lo + 1;
        fill(seg.begin(), seg.begin() + len, 0);
        for (u64 p : small_primes) {
            u64 p2 = p * p;
            if (p2 > hi) break;
            u64 first = max(p2, ((lo + p - 1) / p) * p);
            for (u64 x = first; x <= hi; x += p) seg[x - lo] = 1;
        }
        for (u64 i = 0; i < len; ++i) {
            if (!seg[i]) {
                u64 p = lo + i;
                if (have_prev && p > prev_p + 5) {
                    // Composite run is [prev_p + 1, p - 1], length run_len = p - prev_p - 1 >= 5
                    u64 run_len = p - prev_p - 1;
                    if (p - 1 >= start && prev_p <= R) {
                        ++gaps_checked;
                        u64 k_lim = min(run_len, k_max);
                        // Check odd k >= 5 (and even k >= 14, since k=2,4,6,8,10,12 are proved/in progress)
                        for (u64 k = 5; k <= k_lim; ++k) {
                            if (k % 2 == 0 && k <= 12) continue;
                            u64 m_lo = max(prev_p, L);
                            u64 m_hi = min(p - 1 - k, R);
                            for (u64 m = m_lo; m <= m_hi; ++m) {
                                for (int idx = 0; idx < 5; ++idx) {
                                    test_candidate(m, k, Ns[idx], v2Ns[idx], v3Ns[idx], v5Ns[idx],
                                                   logNs[idx], tested, hits);
                                }
                            }
                        }
                    }
                }
                prev_p = p;
                have_prev = true;
            }
        }
    }

    double elapsed = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "RANGE [" << L << ", " << R << "] DONE: gaps=" << gaps_checked
         << " tested=" << tested << " hits=" << hits << " elapsed=" << elapsed << "s" << endl;
    return 0;
}
