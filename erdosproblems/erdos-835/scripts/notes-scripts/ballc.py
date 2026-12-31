"""Like ball.py but only `nc` colour classes are tracked (others = 'uncoloured').
Each full clique must contain exactly one vertex of each tracked colour; partial cliques at most one.
Optionally complement-closure (each class closed under complement).
usage: ballc.py k r nc [nocomp]
"""
import sys, itertools, time
from pysat.solvers import Cadical153
from pysat.formula import IDPool

k = int(sys.argv[1]); r = int(sys.argv[2]); nc = int(sys.argv[3]); comp = 'nocomp' not in sys.argv
n = 2 * k
B = frozenset(range(k)); Bc = list(range(k, n)); full = frozenset(range(n))
verts = []
for j in range(r + 1):
    for R in itertools.combinations(range(k), j):
        for A in itertools.combinations(Bc, j):
            verts.append((B - set(R)) | set(A))
idx = {v: i for i, v in enumerate(verts)}
pool = IDPool(); X = lambda v, c: pool.id((idx[v], c))
S = Cadical153()
for v in verts:
    for c1 in range(nc):
        for c2 in range(c1 + 1, nc):
            S.add_clause([-X(v, c1), -X(v, c2)])
cl = set()
for v in verts:
    for x in v: cl.add(('T', v - {x}))
    for y in full - v: cl.add(('U', v | {y}))
for kind, s in cl:
    mem = [s | {z} for z in full - s] if kind == 'T' else [s - {z} for z in s]
    inball = [m for m in mem if m in idx]
    for c in range(nc):
        lits = [X(m, c) for m in inball]
        for a in range(len(lits)):
            for b in range(a + 1, len(lits)):
                S.add_clause([-lits[a], -lits[b]])
        if len(inball) == len(mem):
            S.add_clause(lits)
if comp:
    for v in verts:
        w = full - v
        if w in idx and idx[w] > idx[v]:
            for c in range(nc):
                S.add_clause([-X(v, c), X(w, c)]); S.add_clause([X(v, c), -X(w, c)])
S.add_clause([X(B, 0)])
# symmetry: colour-1 neighbours of B form a perfect matching x->y; WLOG x_i -> k+i
if nc >= 2:
    for i in range(k):
        S.add_clause([X((B - {i}) | {k + i}, 1)])
t = time.time(); res = S.solve()
print(f"k={k} r={r} nc={nc} comp={comp} verts={len(verts)}:", "SAT" if res else "UNSAT", f"{time.time()-t:.1f}s", flush=True)
