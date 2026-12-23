"""SAT search for a covering certificate for Erdos #9.
Find residues n_q (q in P, ord_q(2) | L) such that for every (a,b) in (Z/L)^2
some q has 2^a + 2^b = n_q (mod q).  Then every odd n = n_q (mod q) for all q
(and large) is not p + 2^a + 2^b, giving an AP of exceptions.
usage: python cover_sat.py L qmax"""
import sys, itertools
from pysat.solvers import Cadical153

L = int(sys.argv[1]); QMAX = int(sys.argv[2])
P = []
for q in range(3, QMAX + 1, 2):
    if all(q % p for p in range(3, int(q**.5) + 1, 2)) and pow(2, L, q) == 1:
        P.append(q)
print('L', L, 'primes', P)
var = {}
def v(q, r):
    if (q, r) not in var: var[(q, r)] = len(var) + 1
    return var[(q, r)]
s = Cadical153()
pw = {q: [pow(2, a, q) for a in range(L)] for q in P}
for a in range(L):
    for b in range(a, L):
        s.add_clause([v(q, (pw[q][a] + pw[q][b]) % q) for q in P])
for q in P:
    vs = [var[k] for k in var if k[0] == q]
    for x, y in itertools.combinations(vs, 2):
        s.add_clause([-x, -y])
ok = s.solve()
print('SAT' if ok else 'UNSAT', 'vars', len(var))
if ok:
    m = set(x for x in s.get_model() if x > 0)
    print({k[0]: k[1] for k in var if var[k] in m})
