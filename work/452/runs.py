import numpy as np, math, sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 10**8
w = np.zeros(N + 1, dtype=np.int8)
isp = np.ones(N + 1, dtype=bool); isp[:2] = False
for i in range(2, int(N**0.5) + 1):
    if isp[i]:
        isp[i*i::i] = False
for p in np.nonzero(isp)[0]:
    w[p::p] += 1
n = np.arange(N + 1, dtype=np.float64); n[:3] = 3
good = w > np.log(np.log(n))
# longest run in [x,2x] for x = 2^k
k = 4
while 2 * 2**k <= N:
    x = 2**k
    g = good[x:2*x+1].astype(np.int8)
    d = np.diff(np.concatenate(([0], g, [0])))
    st = np.nonzero(d == 1)[0]; en = np.nonzero(d == -1)[0]
    L = (en - st).max() if len(st) else 0
    s = st[(en - st).argmax()] + x
    lx = math.log(x); llx = math.log(lx)
    print(k, x, L, s, round(L / lx, 3), round(L * llx**2 / lx, 3))
    k += 1
