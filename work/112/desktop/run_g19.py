"""run_g19: regular case of k(6,3), one incremental solver for many fixed non-neighbourhoods.

Vertex 0 has N+(0) = 1..5, N-(0) = 6..10, I(0) = 11..29.  Every vertex has out = in = 5, there is no
transitive triangle and no independent 6-set; N+(0) and N-(0) are independent and every arc between
them goes N+ -> N- (else a transitive triangle with 0).  The vertices of N+(0) are interchangeable
once I(0) is fixed, and so are those of N-(0): each side is sorted by its arcs to and from I(0).
The two sorting permutations act on different vertices and leave each other's sort keys unchanged,
so together they are sound.  Each 19-vertex graph H (a line of HFILE: 19 blocks of 8 hex digits,
block i = out-mask of vertex i, then optional fields) is tried as I(0) through assumptions on the
I(0) arcs.  Learnt clauses are consequences of the base formula, so they stay valid across graphs.

Usage: python run_g19.py HFILE START COUNT LOG [solver]
LOG lines: "G <line index> <arcs> UNSAT|SAT <seconds>"; lines already in LOG are skipped.
"""
import itertools, sys, time, os
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

hfile, start, count, logf = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
SOLVER = sys.argv[5] if len(sys.argv) > 5 else 'cadical195'
N = 30; P = list(range(1, 6)); M = list(range(6, 11)); I = list(range(11, 30))
pool = IDPool(); T = pool.id('T'); cl = [[T]]; fixed = {}
for w in range(1, N): fixed[(0, w)] = w in P; fixed[(w, 0)] = w in M
for x, y in itertools.permutations(P + M, 2):
    if not (x in P and y in M): fixed[(x, y)] = False
def A(u, w): return (T if fixed[(u, w)] else -T) if (u, w) in fixed else pool.id(('a', u, w))
def add(c):
    c = [l for l in c if l != -T]
    if T in c: return
    assert c, 'empty clause in the base formula'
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
def card(lits, lo, hi):
    t = sum(l == T for l in lits); lits = [l for l in lits if abs(l) != T]
    assert lo - t <= len(lits) and hi - t >= 0
    if lits and hi - t < len(lits): cl.extend(CardEnc.atmost(lits, bound=hi - t, vpool=pool, encoding=EncType.seqcounter).clauses)
    if lits and lo - t > 0: cl.extend(CardEnc.atleast(lits, bound=lo - t, vpool=pool, encoding=EncType.seqcounter).clauses)
for u in range(1, N):
    others = [w for w in range(N) if w != u]
    card([A(u, w) for w in others], 5, 5); card([A(w, u) for w in others], 5, 5)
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
def sig(x): return [l for i in I for l in (A(x, i), A(i, x))]
for side, nm in ((P, 'P'), (M, 'M')):
    for k in range(len(side) - 1): lex_leq(sig(side[k]), sig(side[k + 1]), (nm, k))

done = set()
if os.path.exists(logf):
    for l in open(logf):
        p = l.split()
        if len(p) >= 4 and p[0] == 'G' and p[3] in ('UNSAT', 'SAT'): done.add(int(p[1]))
lines = [l.split() for l in open(hfile)]
print('base', pool.top, 'vars', len(cl), 'clauses; graphs', len(lines), 'done', len(done), flush=True)
with Solver(name=SOLVER, bootstrap_with=cl) as s, open(logf, 'a') as lg:
    for idx in range(start, min(start + count, len(lines))):
        if idx in done or not lines[idx]: continue
        h = lines[idx][0]; assert len(h) == 19 * 8, len(h)
        out = [int(h[8 * i:8 * i + 8], 16) for i in range(19)]
        asm = [A(I[i], I[j]) if (out[i] >> j & 1) else -A(I[i], I[j]) for i, j in itertools.permutations(range(19), 2)]
        arcs = sum(bin(o).count('1') for o in out)
        t0 = time.time(); r = s.solve(assumptions=asm)
        lg.write(f'G {idx} {arcs} {"SAT" if r else "UNSAT"} {time.time() - t0:.1f}\n'); lg.flush()
        if r:
            m = set(l for l in s.get_model() if l > 0)
            arcl = [(u, w) for u, w in itertools.permutations(range(N), 2) if A(u, w) == T or A(u, w) in m]
            with open(logf + f'.witness{idx}', 'w') as f: f.write(repr(arcl) + '\n')
print('DONE', start, count, flush=True)
