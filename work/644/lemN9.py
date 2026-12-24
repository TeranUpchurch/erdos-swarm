# Round 9, Lemmas M2 / N1 / N2.  Common form: hub E1, avoided double A (size a), hub double B (size b), third double R (size r).
# request: A + (private class of the hub, 1-a-b) + one point of B + S, |S| = t+b-1, S inside E'\A where E' = the anchor containing A, not hub.
# reply G: |G cap E1| < b, forced |G cap E'| >= b.   M: A=P3 (a=p,b=q);  N: A=P2 (a=q,b=p).
# form 1 (r <= t+b-1): R inside S: board of lemM9.   form 2 (r >= t+b-1): S inside R, k = r-(t+b-1) points of R may stay in G.
# usage: python lemN9.py tnum tden which maxtime     which in N1, N2, M2
import sys
from fractions import Fraction as Fr
from eng8 import *
from adB8 import E5
from lemM9 import MASSM
H = Fr(1, 2); QLO = Fr(sys.argv[5]) if len(sys.argv) > 5 else Fr(0); PLO = Fr(sys.argv[6]) if len(sys.argv) > 6 else Fr(0)
PHI = Fr(sys.argv[7]) if len(sys.argv) > 7 else Fr(1)
M2BAND = None
def mass2(t):  # z = (a, b, r, w, n); atoms 0 W, 1 B\W, 2 K=G cap R, 3 R\G, 4 private of E' (all may be in G), 5 A, 6 N=G cap private of E'', 7 private of hub
    return [(0, 0, 0, 0, 1, 0), (0, 0, 1, 0, -1, 0), (1-t, 0, -1, 1, 0, 0), (t-1, 0, 1, 0, 0, 0), (1, -1, 0, -1, 0, 0),
            (0, 1, 0, 0, 0, 0), (0, 0, 0, 0, 0, 1), (1, -1, -1, 0, 0, 0)]
E2 = [(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 4), (2, 5), (2, 7), (5, 6)]
def region(t, which):
    lam = (2-t)/3; bb = 1-2*t/3
    if which == 'N1':   # z = (a=q, b=p, w, g, n)
        c = [(2-t, -1, -2, 0, 0, 0), (0, 0, 1, -1, 0, 0), (0, 0, -1, 0, 1, 0), (2-t, -1, -1, 0, -1, 0), (1, 0, 0, -1, -1, -1),
             (2-t, 0, -2, -1, 0, 0), (t/2, 0, 0, -1, 0, 0)]
        return from_ineqs([Fr(1, 20), t/2, 0, 0, 0], [t/2, bb, t/2, 1, 1], c)    # pieces B and LL: p in [t/2, b], q >= 1/20
    base = [(1-t, 0, -1, 1, 0, 0),      # k >= 0
            (1, 0, -1, 0, -1, -1),      # w+n <= 1-b  (G has >= b points in E')
            (1, 0, -1, -1, 0, -1),      # n <= private of E''
            (1, -1, -1, 0, 0, 0), (1, -1, 0, -1, 0, 0)]
    if which == 'N2':   # a=q <= min(t/2,d(p)), b=p in [lam,bb], r <= q, w <= d(p)
        return from_ineqs([QLO, max(lam, PLO), 0, 0, 0], [t/2, bb, t/2, t/2, 1], base+[(2-t, -1, -2, 0, 0, 0), (0, 1, 0, -1, 0, 0), (2-t, 0, -2, 0, -1, 0)])
    if which == 'M2H':  # a=p, b=q, HH: p <= r <= q
        return from_ineqs([t/2, max(t/2, QLO), t/2, 0, 0], [min(lam, PHI), 1, 1, 1, 1], base+[(0, -1, 1, 0, 0, 0), (1-t/2, -H, -1, 0, 0, 0), (0, 0, 1, 0, -1, 0),
                          (0, -1, 0, 1, 0, 0), (0, 0, 1, -1, 0, 0)])
    if which == 'M2':   # a=p, b=q, LH: r <= t/2
        ex = [(t-1+M2BAND, 0, 1, -1, 0, 0), (-Fr(2, 5), 1, 0, 0, 0, 0)] if M2BAND else []   # r <= q+t-1+band, p >= 2/5
        return from_ineqs([t/2, t/2, 0, 0, 0], [lam, 1, t/2, 1, 1], base+[(0, -1, 1, 0, 0, 0), (1-t/2, -H, -1, 0, 0, 0), (0, 0, 1, 0, -1, 0)]+ex)
if __name__ == '__main__':
    t = Fr(int(sys.argv[1]), int(sys.argv[2])); which = sys.argv[3]
    P = region(t, which); print(which, len(P.V), 'vertices', flush=True)
    if which == 'N1': b = Board(MASSM, E5, 5, t, [3, 5], 'lib9_N1_%d.pkl' % t.denominator)
    else: b = Board(mass2(t), E2, 5, t, [3, 6, 7], 'lib9_%s_%d_%d.pkl' % (which, t.numerator, t.denominator))
    leaves, left = solve(P, b, [], maxtime=float(sys.argv[4]), mindiam=0.01, tl=2)
    for Q in left[:14]: print('LEFT', [round(float(x), 4) for x in cent(Q)], 'diam', round(diam(Q), 3), 'nv', len(Q.V))
