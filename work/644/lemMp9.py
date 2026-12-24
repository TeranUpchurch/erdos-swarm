# Round 9, Lemma M+.  q = extremal value (least max trace over all E3 avoiding P3), t/2 < p <= q <= h(p).
# E3 is ANY member avoiding P3 with |E1 cap E3| = y >= q and |E2 cap E3| = r <= t+q-1.
# request: P3 + Q1 + (y-q+1 points of P2) + S2, P1 in S2 in E2\P3, |S2| = t+q-1.  Then |G cap E1| < q so g = |G cap Q2| >= q.
# z = (p, q, y, w, g, n).  atoms W (w), P2\W (y-w), G2 (g), Phi (1-p-g), P3 (p), N3 (n)
# usage: python lemMp9.py tnum tden maxtime [ymax form: full | cap]
import sys
from fractions import Fraction as Fr
from eng8 import *
from adB8 import E5
MP = [(0, 0, 0, 0, 1, 0, 0), (0, 0, 0, 1, -1, 0, 0), (0, 0, 0, 0, 0, 1, 0), (1, -1, 0, 0, 0, -1, 0), (0, 1, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 1)]
def region(t, plo, phi, ymode='full', qlo=None, extra=()):
    H = Fr(1, 2)
    c = [(0, -1, 1, 0, 0, 0, 0), (1-t/2, -H, -1, 0, 0, 0, 0),   # p <= q <= h(p)
         (0, 0, -1, 1, 0, 0, 0), (1, -1, 0, -1, 0, 0, 0),       # q <= y <= 1-p
         (0, 0, 1, 0, -1, 0, 0),                                # w <= q
         (0, 0, -1, 0, 0, 1, 0), (2-t, -1, -1, 0, 0, -1, 0),    # q <= g <= 2-t-p-q
         (1, 0, 0, 0, -1, -1, -1), (1, 0, 0, -1, 0, 0, -1)]     # w+g+n <= 1, n <= 1-y
    if ymode == 'full': c.append((3-2*t, -1, -1, -1, 0, 0, 0))  # y <= 3-2t-p-q: always available with r <= t+q-1
    elif ymode == 'cap': c.append((2-t, -2, 0, -1, 0, 0, 0))    # y <= 2-t-2p
    return from_ineqs([plo, 0, 0, 0, 0, 0], [phi, 1, 1, 1, 1, 1], c+list(extra))
if __name__ == '__main__':
    t = Fr(int(sys.argv[1]), int(sys.argv[2])); lam = (2-t)/3; mode = sys.argv[4]
    P = region(t, t/2, lam, mode); print(len(P.V), 'vertices', flush=True)
    b = Board(MP, E5, 5, t, [3, 5], 'lib9_Mp.pkl')
    leaves, left = solve(P, b, [], maxtime=float(sys.argv[3]), mindiam=0.01, tl=2)
    for Q in sorted(left, key=diam)[::-1][:12]: print('LEFT', [round(float(x), 4) for x in cent(Q)], 'diam', round(diam(Q), 3), 'nv', len(Q.V))
