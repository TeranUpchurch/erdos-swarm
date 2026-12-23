"""Graphs on 2+(q+1)q vertices (q odd prime): fixed A~O_0, B~O_1, Z_q translating every orbit O_i, and a multiplier k
sending (i,t)->(pi(i),k t), pi fixing 0,1 (or swapping with flag s) with the given cycle type on the other q-1 orbits.
usage: python frob.py q k cycletype(comma) timeout [s]     C4-free, min degree >= q (deg exactly q unless flag 'g')"""
import sys, time, threading
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
q, k = int(sys.argv[1]), int(sys.argv[2]); ct = [int(x) for x in sys.argv[3].split(',')]; tl = float(sys.argv[4])
flag = sys.argv[5] if len(sys.argv) > 5 else ''
assert sum(ct) == q-1
pi = [1, 0] if 's' in flag else [0, 1]; s = 2
for L in ct: pi += [s+(i+1) % L for i in range(L)]; s += L
r = q+1; var = {}; cnt = 0
def nb(i, j, d): yield (i, j, d % q); yield (j, i, -d % q)
for i in range(r):
    for j in range(r):
        for d in range(q):
            if (i == j and d == 0) or (i, j, d) in var: continue
            cnt += 1; a = (i, j, d)
            while a not in var:
                for b in nb(*a): var[b] = cnt
                a = (pi[a[0]], pi[a[1]], a[2]*k % q)
# orbit reps of pairs {(i,0),(j,d)}
cl = set()
for x in (0, 1): # fixed vertex x adjacent to all of O_x: no two vertices of O_x have another common nbr;
    for d in range(1, q):
        for m in range(r):
            for z in range(q):
                if m == x and z in (0, d): continue
                cl.add(frozenset({-var[(x, m, z)], -var[(x, m, (z-d) % q)]}))
for i in range(r):
    for j in range(i, r):
        for d in range(q):
            if i == j and d == 0: continue
            P = []
            for m in range(r):
                for z in range(q):
                    if (m == i and z == 0) or (m == j and z == d): continue
                    P.append(frozenset({-var[(i, m, z)], -var[(j, m, (z-d) % q)]}))
            for a in range(len(P)):
                for b in range(a): cl.add(P[a] | P[b])
# (A, vertex v): common nbrs = nbrs of v in O_0, at most 1
for x in (0, 1):
    for i in range(r):
        L = [var[(i, x, d)] for d in range(q) if (i, x, d) in var]
        for a in range(len(L)):
            for b in range(a): cl.add(frozenset({-L[a], -L[b]}))
S = Solver('cadical153' if 'c' in flag else 'glucose4', bootstrap_with=[list(c) for c in cl]); top = cnt
for i in range(r):
    L = [var[(i, j, d)] for j in range(r) for d in range(q) if (i, j, d) in var]
    f = CardEnc.atleast if 'g' in flag else CardEnc.equals
    e = f(lits=L, bound=q-(i < 2), top_id=top, encoding=EncType.seqcounter); top = max(top, e.nv)
    for c in e.clauses: S.add_clause(c)
t = time.time(); tm = threading.Timer(tl, S.interrupt); tm.start()
R = S.solve_limited(expect_interrupt=True); tm.cancel()
print(q, k, ct, flag, 'vars', cnt, 'clauses', len(cl), 'result', R, '%.1fs' % (time.time()-t), flush=True)
if R:
    M = set(S.get_model()); n = 2+r*q; adj = [set() for _ in range(n)]; ix = lambda i, d: 2+i*q+d % q
    for x in (0, 1):
        for d in range(q): adj[x].add(ix(x, d)); adj[ix(x, d)].add(x)
    for (i, j, d), v in var.items():
        if v in M:
            for z in range(q): adj[ix(i, z)].add(ix(j, z+d)); adj[ix(j, z+d)].add(ix(i, z))
    print('verified', min(map(len, adj)) >= q and all(u not in adj[u] for u in range(n)) and all(len(adj[u] & adj[v]) <= 1 for u in range(n) for v in range(u)))
    for i in range(r): print(i, [sorted(d for d in range(q) if var.get((i, j, d)) in M) for j in range(r)])
