#include <bits/stdc++.h>
#include <gmp.h>
using namespace std;

// Exact check using GMP: prod_{i=1..k}(m+i) == N * prod_{i=1..k}(n+i)
static bool exact_check(uint64_t N, int k, uint64_t n, uint64_t m) {
    // First fast modular checks mod three large primes
    static const uint64_t PRIMES[3] = {1000000007ULL, 1000000009ULL, 998244353ULL};
    for (int pi = 0; pi < 3; ++pi) {
        uint64_t P = PRIMES[pi];
        __uint128_t lhs = 1, rhs = N % P;
        for (int i = 1; i <= k; ++i) {
            lhs = (lhs * ((m + i) % P)) % P;
            rhs = (rhs * ((n + i) % P)) % P;
        }
        if (lhs != rhs) return false;
    }
    mpz_t L, R;
    mpz_init_set_ui(L, 1);
    mpz_init_set_ui(R, N);
    for (int i = 1; i <= k; ++i) {
        mpz_mul_ui(L, L, m + i);
        mpz_mul_ui(R, R, n + i);
    }
    bool ok = (mpz_cmp(L, R) == 0);
    mpz_clear(L);
    mpz_clear(R);
    return ok;
}

static inline int vp(uint64_t x, int p) {
    int c = 0;
    while (x > 0 && x % p == 0) { x /= p; ++c; }
    return c;
}

int main(int argc, char** argv) {
    int shard = (argc > 1) ? atoi(argv[1]) : 0;
    int num_shards = (argc > 2) ? atoi(argv[2]) : 1;

    // Targets: N=9, 16 are sanity self-tests; N=4, 25, 49, 64, 81, 121, 144, 169, 225, 256 are open square targets!
    struct Target { uint64_t N; int k_min; int k_max; uint64_t n_max; };
    vector<Target> targets = {
        {9,   2, 40,  1000},       // self-test: must find (k=3, n=11, m=25)
        {16,  2, 40,  1000},       // self-test: must find (k=3, n=4, m=13)
        {4,   4, 300, 15000000},   // OPEN: erdos_686.variants.four (k=2,3 already proved impossible)
        {25,  3, 300, 10000000},   // OPEN: erdos_686.variants.twenty_five
        {49,  3, 250, 5000000},    // OPEN odd square
        {64,  3, 250, 5000000},    // OPEN 0 mod 4 square
        {81,  3, 250, 5000000},    // OPEN odd square
        {121, 3, 200, 3000000},    // OPEN odd square
        {144, 3, 200, 3000000},    // OPEN 0 mod 4 square
        {169, 3, 200, 3000000},    // OPEN odd square
    };

    // Determine max M needed for prefix tables
    // For N=4, k=4: 4^(1/4)=1.414, n_max=15e6 => m <= 21.3e6.
    // For N=25, k=3: 25^(1/3)=2.924, n_max=10e6 => m <= 29.3e6.
    // For N=169, k=3: 169^(1/3)=5.529, n_max=3e6 => m <= 16.6e6.
    const uint64_t MAX_M = 32000000;
    cout << "Shard " << shard << "/" << num_shards << ": building prefix tables up to " << MAX_M << "..." << endl;

    vector<uint32_t> pv2(MAX_M + 1, 0), pv3(MAX_M + 1, 0), pv5(MAX_M + 1, 0);
    for (uint64_t x = 1; x <= MAX_M; ++x) {
        pv2[x] = pv2[x - 1] + __builtin_ctzll(x);
        uint32_t c3 = 0; uint64_t t = x;
        while (t % 3 == 0) { t /= 3; ++c3; }
        pv3[x] = pv3[x - 1] + c3;
        uint32_t c5 = 0; t = x;
        while (t % 5 == 0) { t /= 5; ++c5; }
        pv5[x] = pv5[x - 1] + c5;
    }
    cout << "Prefix tables ready." << endl;

    uint64_t exact_calls = 0;
    int total_hits = 0;

    for (const auto& tg : targets) {
        uint64_t N = tg.N;
        int v2N = vp(N, 2), v3N = vp(N, 3), v5N = vp(N, 5);
        double logN = log((double)N);
        for (int k = tg.k_min; k <= tg.k_max; ++k) {
            if ((k - tg.k_min) % num_shards != shard) continue;
            double r = pow((double)N, 1.0 / (double)k);
            double half = 0.5 * (k + 1);
            // Maximum n so m + k <= MAX_M
            uint64_t n_lim = tg.n_max;
            uint64_t n_cap = (uint64_t)((double)(MAX_M - k - 5) / r);
            if (n_lim > n_cap) n_lim = n_cap;

            for (uint64_t n = 0; n <= n_lim; ++n) {
                // Fast O(1) estimate of m
                double m_real = r * ((double)n + half) - half;
                uint64_t m_lo = (m_real > (double)(n + k) + 1.0) ? (uint64_t)(m_real - 1.0) : (n + k);
                uint64_t m_hi = (uint64_t)(m_real + 2.0);
                if (m_hi + k > MAX_M) m_hi = MAX_M - k;

                uint32_t need2 = (uint32_t)v2N + (pv2[n + k] - pv2[n]);
                uint32_t need3 = (uint32_t)v3N + (pv3[n + k] - pv3[n]);
                uint32_t need5 = (uint32_t)v5N + (pv5[n + k] - pv5[n]);

                for (uint64_t m = m_lo; m <= m_hi; ++m) {
                    if ((pv2[m + k] - pv2[m]) != need2) continue;
                    if ((pv3[m + k] - pv3[m]) != need3) continue;
                    if ((pv5[m + k] - pv5[m]) != need5) continue;
                    // Fast lgamma check
                    double diff = (lgamma((double)(m + k + 1)) - lgamma((double)(m + 1)))
                                - (logN + lgamma((double)(n + k + 1)) - lgamma((double)(n + 1)));
                    if (fabs(diff) > 1e-6) continue;
                    ++exact_calls;
                    if (exact_check(N, k, n, m)) {
                        ++total_hits;
                        cout << ">>> HIT! N=" << N << " k=" << k << " n=" << n << " m=" << m << endl;
                    }
                }
            }
        }
    }
    cout << "Shard " << shard << " DONE. exact_calls=" << exact_calls << " total_hits=" << total_hits << endl;
    return 0;
}
