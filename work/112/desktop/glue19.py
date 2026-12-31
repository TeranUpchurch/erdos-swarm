"""glue19: regular case of k(6,3) with I(0) fixed to a 19-vertex free(5) graph H (from enum19).
Derived from glue.py.  Every vertex has out = in = 5.  Options after the out.cnf argument:
  lex     the vertices of N+(0), and those of N-(0), are interchangeable once I(0) is fixed:
          sort each side by its arcs to and from I(0) (two separate, commuting permutations, so sound)
  tlow=k  every vertex lies in at least k triangles (valid when 0 has the fewest, k = e(H) - 50)
Usage: python glue19.py HHEX out.cnf [lex] [tlow=k]

Original glue.py docstring: Independent re-check of H30 (Orden), i.e. Schubr Prop. 3.2: no 30-vertex free(6) graph has a vertex of degree 7 or 8.
A vertex v of degree d has I(v) free(5) on 29-d vertices (d=7: Z22; d=8: one of the 2197 free(5) graphs on 21 vertices).
Fix v=0, N+(v)=1..a, N-(v)=a+1..d, I(v)=d+1..29 carrying the base graph J; ask for the remaining arcs.
Encoding written independently of Schubr's satglue.py. Degree window [lo,10] for every vertex (lo=8 once degree 7 is excluded).
Usage: python glue.py JHEX a b lo [out.cnf]     JHEX: n blocks of 8 hex digits, block i = out-neighbour mask of vertex i.
With out.cnf: write DIMACS and exit (certify with: cadical out.cnf out.lrat --lrat && lrat-check out.cnf out.lrat)."""
import itertools, sys, time
from pysat.formula import IDPool, CNF
from pysat.card import CardEnc, EncType
J, a, b, lo = sys.argv[1], 5, 5, 10
OUTF = sys.argv[2]; OPTS = sys.argv[3:]
nI = len(J) // 8; d = a + b; N = 30; assert d + nI + 1 == N, (d, nI)
out = [int(J[8 * i:8 * i + 8], 16) for i in range(nI)]
P = list(range(1, a + 1)); M = list(range(a + 1, d + 1)); I = list(range(d + 1, N))
pool = IDPool(); T = pool.id('T'); cl = [[T]]; fixed = {}
for w in range(1, N): fixed[(0, w)] = w in P; fixed[(w, 0)] = w in M
for x, y in itertools.permutations(P + M, 2):
    if not (x in P and y in M): fixed[(x, y)] = False   # N+, N- independent; arcs only N+ -> N- (else TT3 with v)
for i, j in itertools.permutations(range(nI), 2): fixed[(I[i], I[j])] = bool(out[i] >> j & 1)
def A(u, w): return (T if fixed[(u, w)] else -T) if (u, w) in fixed else pool.id(('a', u, w))
bad = []
def add(c):
    c = [l for l in c if l != -T]
    if T in c: return
    if not c: bad.append(1)
    cl.append(c)
for u, w in itertools.combinations(range(N), 2): add([-A(u, w), -A(w, u)])
E = {}
def e(u, w):
    u, w = min(u, w), max(u, w)
    if (u, w) not in E:
        x, y = A(u, w), A(w, u)
        if T in (x, y): E[(u, w)] = T
        elif x == -T and y == -T: E[(u, w)] = -T
        else:
            z = pool.id(('e', u, w)); E[(u, w)] = z; add([-z, x, y]); add([z, -x]); add([z, -y])
    return E[(u, w)]
for u, v, w in itertools.permutations(range(N), 3): add([-A(u, v), -A(v, w), -A(u, w)])
for S in itertools.combinations(range(N), 6): add([e(x, y) for x, y in itertools.combinations(S, 2)])
if bad: print('base graph violates a constraint: instance trivially UNSAT, check the base'); sys.exit(2)
def card(lits, lo_, hi):
    t = sum(l == T for l in lits); lits = [l for l in lits if abs(l) != T]
    if lo_ - t > len(lits) or hi - t < 0: bad.append(1); return
    if lits and hi - t < len(lits):
        for c in CardEnc.atmost(lits, bound=hi - t, vpool=pool, encoding=EncType.seqcounter).clauses: add(c)
    if lits and lo_ - t > 0:
        for c in CardEnc.atleast(lits, bound=lo_ - t, vpool=pool, encoding=EncType.seqcounter).clauses: add(c)
for u in range(1, N):
    others = [w for w in range(N) if w != u]
    card([A(u, w) for w in others], 5, 5); card([A(w, u) for w in others], 5, 5)
    card([e(u, w) for w in others], lo, 10)
if bad: print('UNSAT (degree window impossible on the fixed part)'); sys.exit(0)
def lex_leq(X, Y, tag):
    eqp = None
    for k, (x, y) in enumerate(zip(X, Y)):
        add(([-eqp] if eqp else []) + [-x, y])
        if k == len(X) - 1: break
        nxt = pool.id(('lexeq', tag, k))
        if eqp: add([-nxt, eqp])
        add([-nxt, -x, y]); add([-nxt, x, -y])
        add(([-eqp] if eqp else []) + [x, y, nxt]); add(([-eqp] if eqp else []) + [-x, -y, nxt])
        eqp = nxt
if 'lex' in OPTS:
    def sig(x): return [l for i in I for l in (A(x, i), A(i, x))]
    for side, nm in ((P, 'P'), (M, 'M')):
        for k in range(len(side) - 1): lex_leq(sig(side[k]), sig(side[k + 1]), (nm, k))
tl = [int(o.split('=')[1]) for o in OPTS if o.startswith('tlow=')]
if tl:
    k = tl[0]
    def tri(u, x, y):
        ls = [A(u, x), A(x, y), A(y, u)]
        if -T in ls: return -T
        nz = [l for l in ls if l != T]
        if not nz: return T
        z = pool.id(('tr',) + tuple(sorted([(u, x), (x, y), (y, u)])))
        for l in nz: add([-z, l])
        add([z] + [-l for l in nz])
        return z
    for u in range(N):
        lits = []
        for x, y in itertools.permutations([w for w in range(N) if w != u], 2):
            t_ = tri(u, x, y)
            if t_ != -T: lits.append(t_)
        card(lits, k, len(lits))
CNF(from_clauses=cl).to_file(OUTF); print('wrote', OUTF, len(cl)); sys.exit(0)

from pysat.solvers import Cadical153
t0 = time.time(); s = Cadical153(bootstrap_with=cl); r = s.solve()
print(f'glue a={a} b={b} lo={lo} J={J[:16]}..: {"SAT" if r else "UNSAT"} {time.time()-t0:.1f}s')
if r:
    m = set(l for l in s.get_model() if l > 0)
    print('WITNESS', [(u, w) for u, w in itertools.permutations(range(N), 2) if A(u, w) == T or A(u, w) in m])
