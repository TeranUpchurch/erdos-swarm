# Round 9, Lemma M (extremality, private class Q1 killed).  z = (p, q, w, g, n)
# request: P3 + Q1 + one point of P2 + S2, P1 in S2 in E2\P3, |S2| = t+q-1.  Then |G cap E1| < q, so g = |G cap Q2| >= q.
# atoms: W = G cap P2 (w), P2\W (q-w), G2 (g), Phi = P1 + Q2\G (1-p-g), P3 (p), N3 = G cap Q3 (n).  Same bad-pair graph E5 as adB8.
# usage: python lemM9.py tnum tden maxtime
import sys
from fractions import Fraction as Fr
from eng8 import *
from adB8 import E5
MASSM = [(0, 0, 0, 1, 0, 0), (0, 0, 1, -1, 0, 0), (0, 0, 0, 0, 1, 0), (1, -1, 0, 0, -1, 0), (0, 1, 0, 0, 0, 0), (0, 0, 0, 0, 0, 1)]
def regionM(t, plo, phi, qlo, qhi, extra=()):
    H = Fr(1, 2)
    c = [(-(1-t), 0, 1, 0, 0, 0),         # q >= 1-t
         (1-t/2, -H, -1, 0, 0, 0),        # q <= h(p)
         (0, 0, 1, -1, 0, 0),             # w <= q
         (0, 0, -1, 0, 1, 0),             # g >= q
         (2-t, -1, -1, 0, -1, 0),         # g <= 2-t-p-q
         (1, 0, 0, -1, -1, -1),           # w+g+n <= 1
         (2-t, -2, -1, 0, 0, 0),          # q <= 2-t-2p (holds in every piece: B by the cap, others since p <= lam)
         ]+list(extra)
    return from_ineqs([plo, qlo, 0, 0, 0], [phi, qhi, 1, 1, 1], c)
if __name__ == '__main__':
    t = Fr(int(sys.argv[1]), int(sys.argv[2])); lam = (2-t)/3
    P = regionM(t, t/2, 1-2*t/3, 0, 1)     # all pieces: p in [t/2, b], q in [1-t, h(p)]
    print(len(P.V), 'vertices', flush=True)
    b = Board(MASSM, E5, 5, t, [3, 5], 'lib9_M.pkl')
    leaves, left = solve(P, b, [], maxtime=float(sys.argv[3]), mindiam=0.004, tl=3)
    for Q in left[:12]: print('LEFT', [round(float(x), 4) for x in cent(Q)], 'diam', round(diam(Q), 3), 'nv', len(Q.V))
