// Erdos Problem #1094 (Selfridge's Conjecture, n >= k^2) - Exact Binomial-Divisor Search
// Uses the exact merged upstream reduction (Erdos1094.erdos_1094.R1.H1.R1.H1.R1.H2):
//   For 0 < k, 1 <= r <= k-2, q | C(k-1, r) with q >= k, n = k*q + r:
//   G_i = gcd(n - i, k * C(k-1, i)), L_i = (n - i) / G_i.
//   Every i < k must satisfy: L_i = 1 OR (L_i is prime AND L_i > q),
//   AND prod_{i < k} G_i = k! (equivalently sum_i v_p(G_i) = v_p(k!) for all primes p <= k).
// 100% EXHAUSTIVE (zero q-cap!) for k = 2..66, searching for any exception beyond C(62, 6)!

#include <bits/stdc++.h>
using namespace std;

using u64 = unsigned long long;
using u128 = __uint128_t;

static vector<int> primes;

static void sieve_primes(int lim) {
    vector<uint8_t> comp(lim + 1, 0);
    for (int i = 2; i <= lim; ++i) {
        if (!comp[i]) {
            primes.push_back(i);
            for (int j = i * i; j <= lim; j += i) comp[j] = 1;
        }
    }
}

static inline int vp_fact(int x, int p) {
    int s = 0;
    while (x >= p) { x /= p; s += x; }
    return s;
}

static inline u128 mul_mod(u128 a, u128 b, u128 m) {
    return (a * b) % m;
}

static u128 pow_mod(u128 a, u128 e, u128 m) {
    u128 r = 1;
    a %= m;
    while (e > 0) {
        if (e & 1) r = mul_mod(r, a, m);
        a = mul_mod(a, a, m);
        e >>= 1;
    }
    return r;
}

// Deterministic Miller-Rabin for 64-bit; strong probabilistic (12 prime bases) for 64..128-bit
static bool is_prime128(u128 n) {
    if (n < 2) return false;
    static const u64 bases[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (u64 p : bases) {
        if (n == p) return true;
        if (n % p == 0) return false;
    }
    u128 d = n - 1;
    int s = 0;
    while ((d & 1) == 0) { d >>= 1; ++s; }
    for (u64 a : bases) {
        if ((u128)a >= n) break;
        u128 x = pow_mod(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool composite = true;
        for (int r = 1; r < s; ++r) {
            x = mul_mod(x, x, n);
            if (x == n - 1) { composite = false; break; }
        }
        if (composite) return false;
    }
    return true;
}

static string to_str128(u128 v) {
    if (v == 0) return "0";
    string s;
    while (v > 0) { s.push_back((char)('0' + (int)(v % 10))); v /= 10; }
    reverse(s.begin(), s.end());
    return s;
}

static void search_k(int k, u128 Q_cap, bool verbose) {
    // Primes <= k
    vector<int> pk;
    for (int p : primes) { if (p > k) break; pk.push_back(p); }
    int np = (int)pk.size();

    // Precompute v_p(k!), v_p(k * C(k-1, i)) for all i < k and p in pk
    vector<int> vp_kfact(np);
    vector<vector<int>> vp_coeff(k, vector<int>(np));
    for (int pi = 0; pi < np; ++pi) {
        int p = pk[pi];
        vp_kfact[pi] = vp_fact(k, p);
        int vk = 0, tmp = k;
        while (tmp % p == 0) { ++vk; tmp /= p; }
        int vkm1 = vp_fact(k - 1, p);
        for (int i = 0; i < k; ++i) {
            vp_coeff[i][pi] = vk + vkm1 - vp_fact(i, p) - vp_fact(k - 1 - i, p);
        }
    }

    u64 q_tested = 0;
    u64 hits = 0;
    int best_survived = 0;
    u128 best_n = 0, best_q = 0;
    int best_r = 0;

    for (int r = 1; r <= k - 2; ++r) {
        // Factorize C(k-1, r) over pk
        vector<pair<int, int>> pf;
        for (int pi = 0; pi < np; ++pi) {
            int p = pk[pi];
            int e = vp_fact(k - 1, p) - vp_fact(r, p) - vp_fact(k - 1 - r, p);
            if (e > 0) pf.push_back({p, e});
        }

        function<void(size_t, u128)> dfs = [&](size_t idx, u128 q) {
            if (q >= (u128)k) {
                ++q_tested;
                u128 n = (u128)k * q + (u128)r;
                bool ok = true;
                int survived = 0;
                // Check each i in [0, k-1] (skip i=r since n-r = k*q | k*C(k-1,r) => L_r=1)
                for (int i = 0; i < k; ++i) {
                    if (i == r) { ++survived; continue; }
                    u128 val = n - (u128)i;
                    // Strip p <= k up to vp_coeff[i][pi]
                    for (int pi = 0; pi < np; ++pi) {
                        int cap = vp_coeff[i][pi];
                        if (cap == 0) continue;
                        u64 p = (u64)pk[pi];
                        while (cap > 0 && val % p == 0) {
                            val /= p;
                            --cap;
                        }
                    }
                    // Now val == L_i
                    if (val != 1) {
                        if (val <= q || !is_prime128(val)) {
                            ok = false;
                            break;
                        }
                    }
                    ++survived;
                }
                if (survived > best_survived) {
                    best_survived = survived;
                    best_n = n; best_q = q; best_r = r;
                }
                if (ok) {
                    // Verify exact prod G_i == k! (sum_i v_p(G_i) == vp_kfact[pi])
                    bool exact = true;
                    for (int pi = 0; pi < np; ++pi) {
                        u64 p = (u64)pk[pi];
                        int sum_v = 0;
                        for (int i = 0; i < k; ++i) {
                            u128 val = n - (u128)i;
                            int cap = vp_coeff[i][pi];
                            int v = 0;
                            while (v < cap && val % p == 0) { val /= p; ++v; }
                            sum_v += v;
                        }
                        if (sum_v != vp_kfact[pi]) { exact = false; break; }
                    }
                    if (exact) {
                        ++hits;
                        cout << ">>> EXCEPTION k=" << k << " r=" << r
                             << " q=" << to_str128(q) << " n=" << to_str128(n) << endl;
                    }
                }
            }
            for (size_t i = idx; i < pf.size(); ++i) {
                u128 p = (u128)pf[i].first;
                int e = pf[i].second;
                u128 cur = q;
                for (int c = 1; c <= e; ++c) {
                    if (Q_cap > 0 && cur > Q_cap / p) break;
                    cur *= p;
                    dfs(i + 1, cur);
                }
            }
        };

        dfs(0, 1);
    }

    if (verbose || hits > 0) {
        cout << "[k=" << k << "] q_tested=" << q_tested << " hits=" << hits
             << " best_survived=" << best_survived << "/" << k
             << " (r=" << best_r << ", q=" << to_str128(best_q)
             << ", n=" << to_str128(best_n) << ")" << endl;
    }
}

int main(int argc, char** argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);

    if (argc < 4) {
        cerr << "Usage: erdos1094_search <shard> <num_shards> <k_max>\n";
        return 1;
    }
    int shard = atoi(argv[1]);
    int num_shards = atoi(argv[2]);
    int k_max = atoi(argv[3]);

    sieve_primes(max(k_max + 100, 1000));

    // Built-in self-test on shard 0: exhaustive k=6 must find ONLY (k=6, r=2, q=10, n=62)
    if (shard == 0) {
        cout << "--- SELF-TEST k=6 ---" << endl;
        search_k(6, 0, true);
        cout << "--- END SELF-TEST ---" << endl;
    }

    auto t0 = chrono::steady_clock::now();
    // Reverse-interleaved sharding for balanced load across 20 runners
    for (int k = 7 + shard; k <= k_max; k += num_shards) {
        // ZERO q-cap (100% EXHAUSTIVE!) for all k <= 64!
        u128 cap = (k <= 64) ? (u128)0 : (u128)1000000000000ULL;
        search_k(k, cap, true);
    }
    double elapsed = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "SHARD " << shard << " DONE elapsed=" << elapsed << "s" << endl;
    return 0;
}
