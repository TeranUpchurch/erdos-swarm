"""Is the all-ones vector in Im(I+A) over F_l, A = adjacency of the odd graph O_k?  usage: imtest.py k l1 l2 ..."""
import sys, itertools, numpy as np, time
k = int(sys.argv[1]); n = 2 * k - 1
V = list(itertools.combinations(range(n), k - 1)); ix = {v: i for i, v in enumerate(V)}; N = len(V)
M0 = np.eye(N, dtype=np.int64)
for v in V:
    comp = [x for x in range(n) if x not in v]
    for u in itertools.combinations(comp, k - 1): M0[ix[v], ix[u]] = 1
def rank_mod(M, l):
    M = M.copy() % l; r = 0; rows, cols = M.shape
    for c in range(cols):
        piv = np.nonzero(M[r:, c])[0]
        if len(piv) == 0: continue
        p = r + piv[0]; M[[r, p]] = M[[p, r]]
        M[r] = (M[r] * pow(int(M[r, c]), -1, l)) % l
        nz = np.nonzero(M[:, c])[0]; nz = nz[nz != r]
        if len(nz): M[nz] = (M[nz] - np.outer(M[nz, c], M[r])) % l
        r += 1
        if r == rows: break
    return r
for l in map(int, sys.argv[2:]):
    t = time.time(); r1 = rank_mod(M0, l); r2 = rank_mod(np.hstack([M0, np.ones((N, 1), dtype=np.int64)]), l)
    print(f'k={k} N={N} l={l}: rank(I+A)={r1}, rank[I+A|1]={r2} -> 1 in image: {r1 == r2}  ({time.time()-t:.1f}s)', flush=True)
