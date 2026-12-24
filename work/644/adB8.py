# Round 8, pocket B: K2 request + gap rule.  z = (p, s, w, g, h); p=|P3|=p0, s=|P1|+|P2|, w=|G cap P3|, g=|G cap Q3|, h=|G cap (Q1+Q2)|
# usage: python adB8.py tnum tden case plo phi maxtime mindiam tl     (plo, phi fractions; case A: p>=1/2 , case B: G close to E2 and E3)
import sys, pickle
from fractions import Fraction as Fr
from eng8 import *
# atoms: 0 W=w, 1 P3'=p-w, 2 G3=g, 3 Phi=1-s-g, 4 P12=s, 5 G12=h
MASS5 = [(0, 0, 0, 1, 0, 0), (0, 1, 0, -1, 0, 0), (0, 0, 0, 0, 1, 0), (1, 0, -1, 0, -1, 0), (0, 0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 1)]
E5 = [(0, 4), (0, 3), (0, 2), (1, 2), (4, 5)]
def region(t, case, plo, phi, smax=1, delta=None):
    c = [(-t, 1, 1, 0, 0, 0),            # p+s >= t
         (1, -1, -1, 0, 0, 0),           # s <= 1-p (else g>=p impossible)
         (-t, 1, 1, -1, 0, 0),           # w <= p+s-t
         (0, -1, 0, 0, 1, 0),            # g >= p
         (1, 0, -1, 0, -1, 0),           # g <= 1-s
         (1, 0, 0, -1, -1, -1),          # w+g+h <= 1
         (2, -2, -1, 0, 0, -1),          # h <= |Q1|+|Q2|
         ] + ([(2*(2-t), -4, -1, 0, 0, 0)] if case != 'C' else [])    # s <= 2d
    if case == 'A': c += [(2*(2-t), -4, 0, -2, 0, -1),   # h <= 2(d-w)
                          (2-t, -2, 0, -1, 0, 0)]        # w <= d
    elif case == 'B': c += [(0, -1, 0, 1, 0, 1)]     # w+h >= w+g2 >= p
    # case C (piece LH): x = q, s = p+r, only g >= x
    if delta is None and len(sys.argv) > 10 and __name__ == "__main__": delta = Fr(sys.argv[10])
    if delta is not None: c.append((1-delta, -1, -1, 0, 0, 0))
    return from_ineqs([plo, 0, 0, 0, 0], [phi, smax, 1, 1, 1], c)
if __name__ == '__main__':
    t = Fr(int(sys.argv[1]), int(sys.argv[2])); case = sys.argv[3]
    plo, phi = Fr(sys.argv[4]), Fr(sys.argv[5]) if sys.argv[5] != 'b' else 1-2*t/3
    P = region(t, case, plo, phi, Fr(sys.argv[9]) if len(sys.argv) > 9 else 1)
    if P is None: print('empty'); sys.exit()
    print(len(P.V), 'vertices', flush=True)
    b = Board(MASS5, E5, 5, t, [3, 5], 'adB8_lib%s_%d_%d.pkl' % (case, t.numerator, t.denominator))
    leaves, left = solve(P, b, [], maxtime=float(sys.argv[6]), mindiam=float(sys.argv[7]), tl=float(sys.argv[8]))
    for Q in left[:25]: print('LEFT', [round(float(x), 4) for x in cent(Q)], 'diam', round(diam(Q), 3), 'nv', len(Q.V))
