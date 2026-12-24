# Round 9: test the rigid balanced request near the HH corner (heuristic, gen9 evaluator).  usage: python gcorner9.py t p,q,r ...
import sys
from fractions import Fraction as Fr
import gen9
from gen9 import *
t = F(sys.argv[1])
for a in sys.argv[2:]:
    p, q, r = (F(x) for x in a.split(',')); P = sizes(p, q, r)
    u = (t-p)/2; reqs = []
    for f in (Fr(1), Fr(1, 2), Fr(0)):          # U1 = part in Q1, rest in P2 ; U2 = part in P1, rest in Q2
        for g in (Fr(1), Fr(1, 2), Fr(0)):
            u1q = min(P[3], u*f); u1p = u-u1q; u2p = min(P[0], u*g); u2q = u-u2p
            if u1p <= P[1] and u2q <= P[4]: reqs.append((u2p, u1p, p, u1q, u2q, Fr(0)))
    bd = Board(mass12(P), E12, 5, t, list(range(6, 12)), None)
    for req in reqs:
        ok, info = evalreq(t, (p, q, r), req, bd, 1.0, True, False)
        print(a, [round(float(x), 3) for x in req], ok, info, flush=True)
        if ok: break
