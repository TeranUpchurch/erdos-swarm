"""H30 check, degree-7 case: in a 30-vertex free(6) graph a vertex v of total degree 7 has
I(v) free(5) on 22 vertices, hence I(v) = Z22 (connection set {1,4,10,17}, the unique one; MOAI/IRW).
Fix v = 0, N+(v) = 1..a, N-(v) = a+1..7, I(v) = 8..29 carrying Z22; search the remaining arcs.
Usage: python lowdeg.py a [proof.drat]   (a = |N+(v)|; by arc reversal a in {5,4} covers all of a+b = 7)."""
import itertools, sys
from pysat.formula import IDPool, CNF
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153
a = int(sys.argv[1]); N = 30; q = 6
P = list(range(1, a + 1)); M = list(range(a + 1, 8)); I = list(range(8, 30))
Z = {(8 + i, 8 + (i + s) % 22) for i in range(22) for s in (1, 4, 10, 17)}
pool = IDPool(); T = pool.id('T'); cl = [[T]]
fixed = {}
for w in range(1, N): fixed[(0, w)] = w in P; fixed[(w, 0)] = w in M
for x, y in itertools.permutations(P + M, 2):
    if not (x in P and y in M): fixed[(x, y)] = False
for x, y in itertools.permutations(I, 2): fixed[(x, y)] = (x, y) in Z
def A(u, w): return (T if fixed[(u, w)] else -T) if (u, w) in fixed else pool.id(('a', u, w))
def add(c):
    c = [l for l in c if l != -T]
    if T not in c: cl.append(c)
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
for S in itertools.combinations(range(N), q): add([e(x, y) for x, y in itertools.combinations(S, 2)])
# sanity: Z22 itself must have no TT3 and alpha <= 4 (these clauses are all fixed)
for c in cl:
    if not c: sys.exit('Z22 sanity failed: fixed part already violates a constraint')
for u in range(1, N):  # out/in-degree <= 5 (implied, helps propagation)
    for side in (0, 1):
        lits = [A(u, w) if side == 0 else A(w, u) for w in range(N) if w != u]
        t = sum(l == T for l in lits); lits = [l for l in lits if abs(l) != T]
        if lits and 5 - t < len(lits):
            for c in CardEnc.atmost(lits, bound=5 - t, vpool=pool, encoding=EncType.seqcounter).clauses: add(c)
s = Cadical153(bootstrap_with=cl, with_proof=len(sys.argv) > 2)
r = s.solve(); print('a =', a, 'clauses', len(cl), 'SAT' if r else 'UNSAT')
if r:
    m = set(l for l in s.get_model() if l > 0)
    print([(u, w) for u, w in itertools.permutations(range(N), 2) if A(u, w) == T or A(u, w) in m])
elif len(sys.argv) > 2:
    CNF(from_clauses=cl).to_file(sys.argv[2] + '.cnf'); open(sys.argv[2], 'w').write('\n'.join(s.get_proof()) + '\n')
