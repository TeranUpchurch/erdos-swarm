"""Degree-reduction SAT model: claw-free double-critical graph with chromatic number k, maximum
degree <= 2(k-3), and an edge xy with deg(x) = Dx, deg(y) = Dy, weight d = |N(x) - N[y]|.

Only degree-independent facts are used (no regularity, no class equation):
  claw-free; omega <= k-2 (double_critical_cliqueFree_pred); every edge at x or y has >= k-2
  common neighbours; weight d >= 2 (no dominating neighbour, no non-adjacency degree 1);
  chi(G[N(c)]) <= k-3 for c in {x, y} (colour G - z - w for an edge zw outside N[c]; colour
  classes inside N(c) have size <= 2 by claw-freeness), i.e. the non-adjacency graph of N(c)
  has a matching of size >= deg(c) - (k-3); no non-adjacency degree 1;
  for each y' in N(c) a (k-2)-colouring of G - c - y' puts exactly deg(c)-1-(k-2) colour pairs
  (non-edges) and the rest singletons on N(c) - y', with every singleton and one end of every
  pair adjacent to y';
  a (k-2)-colouring of G - x - y: every colour on a common neighbour, colour paths
  x - s - w - y for each ordered colour pair, and no recolouring of a vertex that is the unique
  vertex of its colour in N(x)-y, N(y)-x or N(x) & N(y) when it has no neighbour of the target
  colour.
Usage: python sat_dc_deg_2v.py "k=10,Dx=11,Dy=14,d=2[,dump=f.cnf]"
"""
import itertools, sys
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153

arg = sys.argv[1] if len(sys.argv) > 1 else 'k=10,Dx=11,Dy=14,d=2'
opts = dict((o.split('=') + [''])[:2] for o in arg.split(',') if o)
kk = int(opts.get('k', '10')); K = kk - 2
DMAX = 2 * (kk - 3)
Dx = int(opts['Dx']); Dy = int(opts['Dy']); d = int(opts['d'])
nW = Dx - 1 - d; nB = Dy - 1 - nW
assert 2 <= d and nW >= K and nB >= 2 and Dx <= DMAX and Dy <= DMAX, 'infeasible parameters'
X, Y = 0, 1
W = list(range(2, 2 + nW)); A = list(range(2 + nW, 1 + Dx)); B = list(range(1 + Dx, 1 + Dx + nB))
V = [X, Y] + W + A + B
NX = [Y] + W + A; NY = [X] + W + B

pool = IDPool(); cl = []
TRUE = pool.id('TRUE'); cl.append([TRUE])
fixed = {}
for u in V:
    if u != X: fixed[(X, u)] = u in NX
for u in V:
    if u not in (X, Y): fixed[(Y, u)] = u in NY
for P in (A, B):   # N(x) - N[y] and N(y) - N[x] are cliques (claw at x / y)
    for u, v in itertools.combinations(P, 2): fixed[(u, v)] = True
def adj(u, v):
    key = (min(u, v), max(u, v))
    if key in fixed: return TRUE if fixed[key] else -TRUE
    return pool.id(('E',) + key)
def le(lits, k):
    lits = [l for l in lits if l != -TRUE]
    tt = sum(1 for l in lits if l == TRUE); lits = [l for l in lits if l != TRUE]
    if k - tt < 0: cl.append([]); return
    if len(lits) > k - tt: cl.extend(CardEnc.atmost(lits, k - tt, vpool=pool, encoding=EncType.seqcounter).clauses)
def ge(lits, k):
    lits = [l for l in lits if l != -TRUE]
    tt = sum(1 for l in lits if l == TRUE); lits = [l for l in lits if l != TRUE]
    if k - tt <= 0: return
    if len(lits) < k - tt: cl.append([]); return
    cl.extend(CardEnc.atleast(lits, k - tt, vpool=pool, encoding=EncType.seqcounter).clauses)
def eq(lits, k): le(lits, k); ge(lits, k)

for v in V:   # claw-free
    others = [u for u in V if u != v]
    for a, b, c in itertools.combinations(others, 3):
        cl.append([-adj(v, a), -adj(v, b), -adj(v, c), adj(a, b), adj(a, c), adj(b, c)])
for v in V:   # maximum degree
    le([adj(v, u) for u in V if u != v], DMAX)
for N in (NX, NY):     # common neighbours >= k-2
    for v in N:
        ge([adj(v, u) for u in N if u != v], kk - 2)
for S in itertools.combinations(V, kk - 1):   # omega <= k-2
    c_ = [-adj(a, b) for a, b in itertools.combinations(S, 2)]
    if TRUE not in c_: cl.append(c_)

def matching_and_deg1(N, Dc, tag):
    M = {}
    for u, v in itertools.combinations(N, 2):
        m = pool.id(('PM', tag, u, v)); M[(u, v)] = m
        cl.append([-m, -adj(u, v)])
    for u in N:
        le([M[(min(u, v), max(u, v))] for v in N if v != u], 1)
    ge(list(M.values()), Dc - (kk - 3))
    for u in N:   # no non-adjacency degree 1
        for v in N:
            if v != u:
                cl.append([adj(u, v)] + [-adj(u, w) for w in N if w not in (u, v)])
matching_and_deg1(NX, Dx, 'x'); matching_and_deg1(NY, Dy, 'y')

def per_vertex(N, Dc, tag):
    for yy in N:
        Rr = [u for u in N if u != yy]
        Mm = {(u, v): pool.id(('pvM', tag, yy, u, v)) for u, v in itertools.combinations(Rr, 2)}
        def Mv(u, v): return Mm[(min(u, v), max(u, v))]
        for (u, v), m in Mm.items(): cl.append([-m, -adj(u, v)])
        for u in Rr: le([Mv(u, v) for v in Rr if v != u], 1)
        eq(list(Mm.values()), Dc - 1 - K)
        Sx = {u: pool.id(('pvS', tag, yy, u)) for u in Rr}
        for u in Rr:
            inc = [Mv(u, v) for v in Rr if v != u]
            for m in inc: cl.append([-Sx[u], -m])
            cl.append([Sx[u]] + inc)
        for a in Rr:
            cl.append([adj(yy, a), -Sx[a]])
            for b in Rr:
                if b != a: cl.append([adj(yy, a), adj(yy, b), -Mv(a, b)])
if 'nopv' not in opts:
    per_vertex(NX, Dx, 'x'); per_vertex(NY, Dy, 'y')

R = W + A + B
C = {(v, i): pool.id(('C', v, i)) for v in R for i in range(K)}
for v in R:
    cl.append([C[(v, i)] for i in range(K)])
    for i, j in itertools.combinations(range(K), 2): cl.append([-C[(v, i)], -C[(v, j)]])
for a, b in itertools.combinations(R, 2):
    for i in range(K): cl.append([-adj(a, b), -C[(a, i)], -C[(b, i)]])
for i in range(K): cl.append([C[(w, i)] for w in W])
S_ = W + A; T_ = W + B
for i in range(K):
    for j in range(K):
        if i == j: continue
        aux = []
        for s in S_:
            for w in T_:
                if s == w: continue
                tv = pool.id(('P', i, j, s, w)); aux.append(tv)
                cl.append([-tv, adj(s, w)]); cl.append([-tv, C[(s, j)]]); cl.append([-tv, C[(w, i)]])
        cl.append(aux)
if 'dump' in opts:
    nv = max(abs(l) for c_ in cl for l in c_)
    allc = [[TRUE]]
    for c_ in cl:
        if TRUE in c_: continue
        c2 = sorted(set(l for l in c_ if l != -TRUE))
        if any(-l in c2 for l in c2): continue
        allc.append(c2)
    with open(opts['dump'], 'w', newline='\n') as f_:
        f_.write('p cnf %d %d\n' % (nv, len(allc)))
        for c_ in allc: f_.write(' '.join(map(str, c_)) + ' 0\n')
    print('DUMPED', arg, nv, len(allc)); sys.exit(0)
with Cadical153(bootstrap_with=cl) as s:
    r = s.solve()
    print('DROP', arg, 'RESULT', 'SAT' if r else 'UNSAT')
