"""1) lattice check of F(z)  2) constant of Theorem 2  3) greedy rule continued from structured prefixes."""
import math
import numpy as np
K = 3000
for z in (0.1, 0.3, 0.4726, 0.8):
    s = math.sqrt(1 - z)
    i = np.arange(K)
    jmax = np.minimum(K, np.floor(np.sqrt(i * i + z * K * K)))
    print("F", z, (jmax - i).sum() / K**2, z / 2 * (1 / (1 + s) + math.atanh(s)))
g = lambda s: 1 / (1 + s) + math.atanh(s)
for rho in (1.5, 2, 3, 4, 5, 10):
    lo, hi = 0.0, 1 - 1e-15
    for _ in range(100):
        m = (lo + hi) / 2
        if g(m) < rho: lo = m
        else: hi = m
    print("rho", rho, "s", lo, "c", rho * (1 - lo * lo) / 2)
def run(prefix, L):
    cov = np.zeros(L + 1, dtype=np.uint8); P = [0]; P = np.zeros(L, dtype=np.int64); k = 0; a = []
    def add(m):
        nonlocal k
        k += 1; P[k] = P[k-1] + m; a.append(m)
        lo = np.searchsorted(P[:k], P[k] - L); cov[P[k] - P[lo:k]] = 1
    for m in prefix: add(m)
    for m in range(prefix[-1] + 1, L + 1):
        if not cov[m]: add(m)
    return np.array(a)
M = 1000; L = 1000 * M
pre = {"odd": range(1, M, 2), "1mod3": range(1, M, 3), "half": range(M // 2, M), "even": range(2, M, 2),
       "tenths": range(M // 10, M), "single": [M]}
for nm, p in pre.items():
    a = run(list(p), L)
    print(nm, [round(np.searchsorted(a, x, side='right') / x, 3) for x in (M, 3*M, 10*M, 30*M, 100*M, 300*M, L)],
          "max ratio of consecutive terms after prefix %.2f" % (a[len(p):] / a[len(p)-1:-1]).max())
