"""Greedy sequence for given n up to LIMIT; checks the inequalities of partial.md."""
import sys, math
import numpy as np
n = int(sys.argv[1]); L = int(sys.argv[2])
cov = np.zeros(L + 1, dtype=np.uint8)
P = np.zeros(4 * 10**6, dtype=np.int64)
k = 0; m = n; a = []
while m <= L:
    if not cov[m]:
        a.append(m); k += 1
        P[k] = P[k - 1] + m
        lo = np.searchsorted(P[:k], P[k] - L)
        cov[P[k] - P[lo:k]] = 1
    m += 1
a = np.array(a); K = len(a)
idx = np.arange(1, K + 1)
print("n", n, "first", a[:20], "count", K)
print("max a_{k+1}/k^2 for k>=5,20,100,1000:", [round(float((a[t:] / idx[t-1:-1]**2.0).max()), 4) for t in (5, 20, 100, 1000)])
S = np.cumsum(1.0 / a)
x = 10
while x <= L:
    c = int(np.searchsorted(a, x, side='right'))
    if c:
        lx = math.log(x)
        w = math.sqrt(x) / lx
        c0 = int(np.searchsorted(a, w, side='right'))
        mass = S[c-1] - (S[c0-1] if c0 else 0)
        # lemma: x-n <= sum min(x/a, sqrt(2x)+1)
        rhs = np.minimum(x / a[:c], math.sqrt(2*x) + 1).sum()
        print(x, "A", c, "A/x %.4f" % (c/x), "A log/(x loglog) %.3f" % (c*lx/x/math.log(lx)),
              "sum1/a %.3f" % S[c-1], "loglog/log2 %.3f" % (math.log(lx)/math.log(2)),
              "window mass %.3f" % mass, "lemma", rhs >= x - n)
    x *= 10 if x * 10 <= L else 2
# density bound A(N) <= N/2 + 1 + A(N/4)
N = np.arange(1, min(L, 10**6) + 1)
AN = np.searchsorted(a, N, side='right'); A4 = np.searchsorted(a, N // 4, side='right')
print("density lemma ok:", bool((AN <= N / 2 + 2 + A4).all()))
