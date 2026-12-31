r"""Radius-2 local abstraction (CNF benchmark).
Symbols F_p = {0..k}, c(B)=0.  L[x][y] in {1..k}, Latin (rows x in R (subset of B), columns y in C=all k).
Z[{x,x'},{y,y'}] in {0..k}.
 (b) fixed x,x',y : y' -> Z bijection onto F_p \ {L[x][y], L[x'][y]}        (needs all columns: full)
 (c) fixed x,y,y' : x' -> Z injective, avoiding {L[x][y],L[x][y']}; bijection onto complement if R = all rows.
usage: loc.py k m [fixL]   (m = number of rows used)
"""
import sys, itertools, time
from pysat.solvers import Cadical153
from pysat.formula import IDPool

k = int(sys.argv[1]); m = int(sys.argv[2]); opts = sys.argv[3:]; fixL = 'cyc' in opts
C_EXACT = 'noexact' not in opts; C0ONLY = 'c0only' in opts; NOAVOID = 'noavoid' in opts
p = k + 1
R = range(m); C = range(k)
pool = IDPool()
Lv = lambda x, y, s: pool.id(('L', x, y, s))
Zv = lambda x1, x2, y1, y2, s: pool.id(('Z', min(x1, x2), max(x1, x2), min(y1, y2), max(y1, y2), s))
S = Cadical153()
def exactly_one(lits):
    S.add_clause(lits)
    for a in range(len(lits)):
        for b in range(a + 1, len(lits)):
            S.add_clause([-lits[a], -lits[b]])
def at_most_one(lits):
    for a in range(len(lits)):
        for b in range(a + 1, len(lits)):
            S.add_clause([-lits[a], -lits[b]])
# L latin on symbols 1..k (rows R partial if m<k)
for x in R:
    for y in C:
        exactly_one([Lv(x, y, s) for s in range(1, p)])
    for s in range(1, p):
        exactly_one([Lv(x, y, s) for y in C])
for y in C:
    for s in range(1, p):
        (exactly_one if m == k else at_most_one)([Lv(x, y, s) for x in R])
# Z one value each
for x1, x2 in itertools.combinations(R, 2):
    for y1, y2 in itertools.combinations(C, 2):
        exactly_one([Zv(x1, x2, y1, y2, s) for s in range(p)])
# (b): fixed x1,x2,y : over y'!=y values distinct, and Z != L[x1][y], L[x2][y]
for x1, x2 in itertools.combinations(R, 2):
    for y in C:
        for s in range(p):
            lits = [Zv(x1, x2, y, yy, s) for yy in C if yy != y]
            at_most_one(lits)
            if s == 0:
                S.add_clause(lits)
            else:
                # s present iff s not in {L[x1][y], L[x2][y]}
                S.add_clause(lits + [Lv(x1, y, s), Lv(x2, y, s)])
                for l in lits:
                    S.add_clause([-l, -Lv(x1, y, s)]); S.add_clause([-l, -Lv(x2, y, s)])
# (c): fixed x,y1,y2 : over x' in R\x distinct, avoid L[x][y1], L[x][y2]; full if m==k
for x in R:
    for y1, y2 in itertools.combinations(C, 2):
        for s in range(p):
            lits = [Zv(x, xx, y1, y2, s) for xx in R if xx != x]
            if not (C0ONLY and s > 0): at_most_one(lits)
            if s > 0:
                if not NOAVOID:
                    for l in lits:
                        S.add_clause([-l, -Lv(x, y1, s)]); S.add_clause([-l, -Lv(x, y2, s)])
                if m == k and C_EXACT and not C0ONLY:
                    S.add_clause(lits + [Lv(x, y1, s), Lv(x, y2, s)])
            elif m == k and C_EXACT:
                S.add_clause(lits)
# symmetry: row 0 = 1..k ; column 0 sorted
for y in C:
    S.add_clause([Lv(0, y, y + 1)])
for x in R:
    S.add_clause([Lv(x, 0, x + 1)])
if fixL:  # cyclic latin square L[x][y] = (x+y mod k)+1
    for x in R:
        for y in C:
            S.add_clause([Lv(x, y, (x + y) % k + 1)])
t = time.time()
res = S.solve()
print(f"k={k} m={m} opts={opts}:", "SAT" if res else "UNSAT", f"{time.time()-t:.1f}s", flush=True)
if res:
    mod = set(l for l in S.get_model() if l > 0)
    for x in R:
        print([next(s for s in range(1, p) if Lv(x, y, s) in mod) for y in C])
