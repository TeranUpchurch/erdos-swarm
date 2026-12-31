"""Local SAT test for Erdos 835: is a proper (k+1)-colouring of the radius-r ball of J(2k,k)
around B={0..k-1} possible, with full cliques rainbow, partial cliques proper, complement-closure?
usage: ball.py k r [timeout_s]
"""
import sys, itertools, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

k = int(sys.argv[1]); r = int(sys.argv[2])
p = k + 1; n = 2 * k
B = frozenset(range(k)); Bc = list(range(k, n))
full = frozenset(range(n))
verts = []
for j in range(r + 1):  # distance j: remove j from B, add j from Bc
    for R in itertools.combinations(range(k), j):
        for A in itertools.combinations(Bc, j):
            verts.append((B - set(R)) | set(A))
idx = {v: i for i, v in enumerate(verts)}
print(f"k={k} r={r} verts={len(verts)}", flush=True)
pool = IDPool()
X = lambda v, c: pool.id((idx[v], c))
S = Cadical153()
for v in verts:
    S.add_clause([X(v, c) for c in range(p)])
    for c1 in range(p):
        for c2 in range(c1 + 1, p):
            S.add_clause([-X(v, c1), -X(v, c2)])
# cliques
cl = set()
for v in verts:
    for x in v:
        cl.add(('T', v - {x}))
    for y in full - v:
        cl.add(('U', v | {y}))
nfull = 0
for kind, s in cl:
    if kind == 'T':
        mem = [s | {z} for z in full - s]
    else:
        mem = [s - {z} for z in s]
    inball = [m for m in mem if m in idx]
    for c in range(p):
        lits = [X(m, c) for m in inball]
        for a in range(len(lits)):
            for b in range(a + 1, len(lits)):
                S.add_clause([-lits[a], -lits[b]])
        if len(inball) == p:
            S.add_clause(lits)
    if len(inball) == p:
        nfull += 1
# complement closure
ncomp = 0
for v in verts:
    w = full - v
    if w in idx and idx[w] > idx[v]:
        ncomp += 1
        for c in range(p):
            S.add_clause([-X(v, c), X(w, c)])
            S.add_clause([X(v, c), -X(w, c)])
# symmetry breaking: c(B)=0; row x=0 of L: c(B-0+y_j)=j+1; column y0: c(B-i+k)=i+1
S.add_clause([X(B, 0)])
for j, y in enumerate(Bc):
    S.add_clause([X((B - {0}) | {y}, j + 1)])
for i in range(k):
    S.add_clause([X((B - {i}) | {k}, i + 1)])
print(f"full cliques={nfull} complement pairs={ncomp}", flush=True)
t = time.time()
res = S.solve()
print("SAT" if res else "UNSAT", f"{time.time()-t:.1f}s", flush=True)
