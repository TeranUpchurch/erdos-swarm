import numpy as np, math, sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 10**6
# sieve primes
s = np.ones(N+1, bool); s[:2] = False
for i in range(2, int(N**0.5)+1):
    if s[i]: s[i*i::i] = False
primes = np.nonzero(s)[0]
f = np.zeros(N+1)
ns = np.arange(N+1)
for p in primes:
    p = int(p)
    ok = np.ones(N+1, bool)
    m = ns.copy()
    while True:
        d = m % p
        ok &= d <= (p-1)//2
        m //= p
        if not m.any(): break
    ok[:p] = False  # need p <= n
    f[ok] += 1.0/p
i = int(np.argmax(f)); print("max f up to", N, "at n =", i, f[i])
top = np.argsort(-f)[:10]; print([(int(t), round(f[t], 6)) for t in top])
# heuristic exponent for restricting digits in the first k odd primes simultaneously
e = 1.0; S = 0
for p in [3,5,7,11,13,17,19,23]:
    e += math.log((p+1)/2)/math.log(p) - 1; S += 1/p
    print(p, "exponent", round(e, 4), "sum 1/p", round(S, 4))
