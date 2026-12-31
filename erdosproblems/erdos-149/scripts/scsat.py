"""Exact SAT search: does a graph on n vertices with max degree <= D contain a strong clique
of >= T edges (edges pairwise sharing a vertex or joined by an edge)?
usage: py -3.13 scsat.py D T n [timeout_s]
"""
import sys, itertools, time, threading
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical195

D, T, n = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
tmo = float(sys.argv[4]) if len(sys.argv) > 4 else 600
pool = IDPool()
pairs = list(itertools.combinations(range(n), 2))
x = {p: pool.id(('x',) + p) for p in pairs}
f = {p: pool.id(('f',) + p) for p in pairs}
def X(a, b): return x[(min(a, b), max(a, b))]
cl = []
for p in pairs: cl.append([-f[p], x[p]])
for (a, b), (c, d) in itertools.combinations(pairs, 2):
    if len({a, b, c, d}) < 4: continue
    cl.append([-f[(a, b)], -f[(c, d)], X(a, c), X(a, d), X(b, c), X(b, d)])
for v in range(n):
    lits = [X(v, u) for u in range(n) if u != v]
    cl += CardEnc.atmost(lits, bound=D, vpool=pool, encoding=EncType.seqcounter).clauses
cl += CardEnc.atleast([f[p] for p in pairs], bound=T, vpool=pool, encoding=EncType.totalizer).clauses
# light symmetry breaking: vertex 0 is an endpoint of a clique edge (0,1)
cl.append([f[(0, 1)]])
s = Cadical195(bootstrap_with=cl)
timer = threading.Timer(tmo, lambda: s.interrupt()); timer.start()
t0 = time.time()
r = s.solve_limited(expect_interrupt=True)
timer.cancel()
el = time.time() - t0
if r is True:
    mdl = set(l for l in s.get_model() if l > 0)
    E = [p for p in pairs if x[p] in mdl]; F = [p for p in pairs if f[p] in mdl]
    print(f"SAT D={D} T={T} n={n} ({el:.1f}s) |E|={len(E)} |F|={len(F)}")
    print("E", E); print("F", F)
elif r is False:
    print(f"UNSAT D={D} T={T} n={n} ({el:.1f}s)")
else:
    print(f"TIMEOUT D={D} T={T} n={n} ({el:.1f}s)")
