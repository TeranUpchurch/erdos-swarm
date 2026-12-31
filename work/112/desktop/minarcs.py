"""Min/max number of arcs of a free(q) graph on n vertices (no transitive triangle, no independent q-set), by SAT.
Usage: python minarcs.py n q K [min|max]   asks: is there one with <= K arcs (min) or >= K arcs (max)?"""
import itertools, sys, time
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153
n, q, K = map(int, sys.argv[1:4]); mode = sys.argv[4] if len(sys.argv) > 4 else 'min'
da = sys.argv[5] if len(sys.argv) > 5 else ''  # 'a,b': vertex 0 has min degree a+b, N+(0)={1..a}, N-(0)={a+1..a+b}
pool = IDPool(); cl = []
A = lambda u, w: pool.id(('a', u, w))
for u, w in itertools.combinations(range(n), 2): cl.append([-A(u, w), -A(w, u)])
E = {}
for u, w in itertools.combinations(range(n), 2):
    z = pool.id(('e', u, w)); E[(u, w)] = z; cl += [[-z, A(u, w), A(w, u)], [z, -A(u, w)], [z, -A(w, u)]]
e = lambda u, w: E[(min(u, w), max(u, w))]
for u, v, w in itertools.permutations(range(n), 3): cl.append([-A(u, v), -A(v, w), -A(u, w)])
for S in itertools.combinations(range(n), q): cl.append([e(x, y) for x, y in itertools.combinations(S, 2)])
for u in range(n):  # out/in-neighbourhoods independent => out, in <= q-1
    o = [w for w in range(n) if w != u]
    cl += CardEnc.atmost([A(u, w) for w in o], bound=q - 1, vpool=pool, encoding=EncType.seqcounter).clauses
    cl += CardEnc.atmost([A(w, u) for w in o], bound=q - 1, vpool=pool, encoding=EncType.seqcounter).clauses
if da:
    a, b = map(int, da.split(',')); dl = a + b
    for w in range(1, n):
        cl.append([A(0, w)] if 1 <= w <= a else [-A(0, w)]); cl.append([A(w, 0)] if a < w <= dl else [-A(w, 0)])
    for u in range(1, n):
        cl += CardEnc.atleast([e(u, w) for w in range(n) if w != u], bound=dl, vpool=pool, encoding=EncType.seqcounter).clauses
lits = list(E.values())
enc = CardEnc.atmost if mode == 'min' else CardEnc.atleast
cl += enc(lits, bound=K, vpool=pool, encoding=EncType.totalizer).clauses
# symmetry breaking (sound): vertex 0 has minimum (min mode) / maximum (max mode) degree is NOT added; keep it plain.
t0 = time.time(); s = Cadical153(bootstrap_with=cl); r = s.solve()
print(f'n={n} q={q} {mode} K={K}: {"SAT" if r else "UNSAT"} {time.time()-t0:.1f}s', flush=True)
if r:
    m = set(l for l in s.get_model() if l > 0)
    arcs = [(u, w) for u, w in itertools.permutations(range(n), 2) if A(u, w) in m]
    print('arcs', len(arcs), arcs)
