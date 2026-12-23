"""Combine elementary rigorous bounds on f(p,r) = independence exponent of graphs
in which every p-set spans <= r edges (r = C(p,2)-q). Report adjacent steps r -> r+1
(= q -> q-1) that are proved strict: L(p,r) > U(p,r+1).
Exponents are Fractions."""
from fractions import Fraction as Fr
from math import comb
import sys
PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 10
L = {}; U = {}

def turan(p, t):  # ex(p, K_{t+1}) = edges of Turan graph T(p,t)
    q, r = divmod(p, t)
    return (comb(p, 2) - r * comb(q + 1, 2) - (t - r) * comb(q, 2))

def getL(p, r):
    if p <= 1: return Fr(1)
    if r < 0: return Fr(1)  # vacuous (only tiny graphs)
    if r >= comb(p, 2): return Fr(0)
    return L[(p, r)]

for p in range(2, PMAX + 1):
    for r in range(0, comb(p, 2)):
        best = Fr(0)
        if r <= p - 2: best = Fr(1)
        else:
            k = r - (p - 1)
            j = (p - 1) // (k + 2)
            if j >= 1: best = max(best, Fr(j, j + 1))  # sphere argument
            # K_s-free: smallest s with C(s,2) > r and s<=p -> Ramsey/Erdos-Szekeres 1/(s-1)
            for s in range(2, p + 1):
                if comb(s, 2) > r:
                    best = max(best, Fr(1, s - 1)); break
            # neighbourhood recursion and codegree recursion, joint optimisation
            x = getL(p - 1, r - (p - 1))
            y = getL(p - 2, r - 2 * (p - 2)) if p >= 4 else Fr(0)
            # minimise over a in [0,1] max(1-a, a*x, (2a-1)*y); piecewise linear -> check breakpoints
            cands = [Fr(0), Fr(1), Fr(1, 2)]
            if x > 0: cands.append(1 / (1 + x))
            if y > 0: cands.append((1 + y) / (1 + 2 * y))
            if x != 2 * y and (2 * y - x) != 0: cands.append(y / (2 * y - x))
            val = min(max(1 - a, a * x, (2 * a - 1) * y) for a in cands if 0 <= a <= 1)
            # the true min over a of a max of lines is attained at a breakpoint
            best = max(best, val)
        L[(p, r)] = best
    # monotone in r
    for r in range(comb(p, 2) - 2, -1, -1):
        L[(p, r)] = max(L[(p, r)], L[(p, r + 1)])
    for r in range(0, comb(p, 2)):
        u = Fr(1) if r <= p - 2 else Fr(p - 2, r)
        for t in range(1, p):  # K_{t+1}-free graphs: every p-set spans <= turan(p,t)
            if turan(p, t) <= r: u = min(u, Fr(1, t))
        U[(p, r)] = u
    for r in range(1, comb(p, 2)):
        U[(p, r)] = min(U[(p, r)], U[(p, r - 1)])

for p in range(3, PMAX + 1):
    strict = []; openl = []
    for r in range(p - 2, comb(p, 2) - 1):
        q = comb(p, 2) - r  # step c(p,q-1) < c(p,q)
        if L[(p, r)] > U[(p, r + 1)]: strict.append(q)
        else: openl.append((q, str(L[(p, r)]), str(U[(p, r + 1)])))
    print(p, 'strict q:', strict)
    print('   open (q, L(q), U(q-1)):', openl)
