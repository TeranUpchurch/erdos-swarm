"""Reduced covering search. One factor of each Fermat number F_0..F_{T-1} is fixed to n_q = 0; this kills
all pairs with v_2(b-a) < T. The remaining lines are b = a + j with j = 0 mod 2^T. Cover them with the other primes q
(ord_q(2) | L, q <= qmax, q not in the killing set).
usage: python reduced_sat.py T K qmax   (L = 2^T * K, K odd)"""
import sys, itertools, math
from pysat.solvers import Cadical153
T, K, QMAX = map(int, sys.argv[1:4])
L = 2**T * K
kill = {3, 5, 17, 257, 65537, 641, 274177}
P = [q for q in range(3, QMAX + 1, 2)
     if all(q % p for p in range(3, int(q**.5) + 1, 2)) and pow(2, L, q) == 1 and q not in kill]
def order(q):
    d, x = 1, 2 % q
    while x != 1: x = 2 * x % q; d += 1
    return d
Lp = 1
for q in P: Lp = Lp * order(q) // math.gcd(Lp, order(q))
print('L', L, "a-period", Lp, 'primes', P)
var = {}
def v(q, r):
    if (q, r) not in var: var[(q, r)] = len(var) + 1
    return var[(q, r)]
s = Cadical153(); nc = 0
for jp in range(K):
    j = 2**T * jp
    for a in range(Lp):
        s.add_clause([v(q, pow(2, a, q) * (1 + pow(2, j, q)) % q) for q in P]); nc += 1
for q in P:
    vs = [var[k] for k in var if k[0] == q]
    for x, y in itertools.combinations(vs, 2): s.add_clause([-x, -y])
print('clauses', nc, 'vars', len(var), flush=True)
ok = s.solve()
print('SAT' if ok else 'UNSAT')
if ok:
    m = set(x for x in s.get_model() if x > 0)
    print({k[0]: k[1] for k in var if var[k] in m})
