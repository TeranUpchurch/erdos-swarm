"""Is J(n,w) c-colourable?  usage: jcol.py n w c"""
import sys, itertools, time
from pysat.solvers import Solver
n, w, c = map(int, sys.argv[1:4])
V = list(itertools.combinations(range(n), w)); ix = {v: i for i, v in enumerate(V)}
x = lambda i, a: i * c + a + 1
cl = [[x(i, a) for a in range(c)] for i in range(len(V))]
for v in V:
    S = set(v)
    for a in v:
        for b in range(n):
            if b in S: continue
            u = tuple(sorted(S - {a} | {b})); j = ix[u]
            if j > ix[v]:
                for col in range(c): cl.append([-x(ix[v], col), -x(j, col)])
# symmetry: the k+1... fix a clique: w-subsets of {0..w} get colours 0..w
for a, sub in enumerate(itertools.combinations(range(w + 1), w)):
    if a < c: cl.append([x(ix[sub], a)])
s = Solver(name='cadical153', bootstrap_with=cl); t = time.time(); r = s.solve()
print(f'J({n},{w}) {c}-colourable:', r, f'{time.time()-t:.1f}s')
