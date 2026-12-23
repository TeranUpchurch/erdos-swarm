import numpy as np, sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 10**8
s = np.ones(N+1, dtype=bool); s[:2] = False
for q in range(2, int(N**.5)+1):
    if s[q]: s[q*q::q] = False
p = np.nonzero(s)[0].astype(np.int64)
M = len(p)
# n index (0-based), require n+i < M; only consider n < M/2 so all i<n available
L = M//2
idx = np.arange(1, L)
best = np.full(L-1, 10**18, dtype=np.int64)
cand = idx.copy(); cur = np.full(len(cand), 10**18, dtype=np.int64)
I = 1
while len(cand) and I < L:
    ok = cand > I
    D = np.where(ok, p[np.minimum(cand+I, M-1)] + p[np.maximum(cand-I, 0)] - 2*p[cand], 10**18)
    cur = np.minimum(cur, D)
    keep = cur >= 2   # only track n with f(n)-2p_n >= 2
    cand, cur = cand[keep], cur[keep]
    if I in (1,2,5,10,100,1000,10000) : print('i<=',I,'cand',len(cand), flush=True)
    done = cand <= I+1
    for n, v in zip(cand[done], cur[done]):
        pass
    I += 1
    if I > 20000: break
# remaining candidates: verify fully
res = []
for n, v in zip(cand, cur):
    if n < 2: continue
    i =np.arange(1, n)
    v2 = int((p[n+i] + p[n-i]).min() - 2*p[n])
    res.append((v2, int(n)+1, int(p[n])))
res.sort(reverse=True)
print('count with f-2p>=2:', len(res))
from collections import Counter
print(Counter(r[0] for r in res))
rec = -1
for v, n, pn in sorted(res, key=lambda r: r[1]):
    if v > rec: rec = v; print('record', v, 'n=', n, 'p_n=', pn)
