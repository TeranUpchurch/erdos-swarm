# Round 8: static six rows + light + K1 + K2 over the whole profile region, by facet splitting (eng8.py).
# usage: python stat8.py tnum tden piece maxtime mindiam tl
# profile z = (p,q,r) = (|E1E2|, |E1E3|, |E2E3|).  pieces: B, LL, LH, HH with the gap cap min(t/2, 2-t-2p).
import sys, pickle
from fractions import Fraction as Fr
from eng8 import *
def pieces(t):
    lam = (2-t)/3; b = 1-2*t/3; H = Fr(1, 2)
    qr = (0, 0, 1, -1)                      # q >= r
    big = [(1-t/2, -H, -1, 0)]              # q <= h(p)
    return {
     'B': ([lam, 0, 0], [b, t/2, t/2], [qr, (2-t, -2, -1, 0)]),
     'LL': ([t/2, 0, 0], [lam, t/2, t/2], [qr]),
     'LH': ([t/2, t/2, 0], [lam, 1, t/2], big+[(0, -1, 1, 0)]),
     'HH': ([t/2, t/2, t/2], [lam, 1, 1], big+[(0, -1, 0, 1), qr])}
def lintests(t):
    e = {'p': (0, 1, 0, 0), 'q': (0, 0, 1, 0), 'r': (0, 0, 0, 1)}
    F = lambda c0, cx, cs, x: tuple(Fr(c0 if i == 0 else 0)+cx*e[x][i]+cs*sum(e[y][i] for y in 'pqr' if y != x) for i in range(4))
    out = []
    for x in 'pqr':
        out.append(Lin('K1'+x, [F(t, -1, -1, x), F(3*t-1, -2, 0, x), F(3*t-1, 0, -3, x)]))
        out.append(Lin('K2'+x, [F(-t, 1, 1, x), F(t, 0, -1, x), F(3*t-1, -2, 0, x), F(7*t-2, -4, -3, x), F(4*t-1, -2, -3, x)]))
    return out
# atoms: P1 = r, P2 = q, P3 = p, Q1 = 1-q-p, Q2 = 1-r-p, Q3 = 1-r-q
MASS = [(0, 0, 0, 1), (0, 0, 1, 0), (0, 1, 0, 0), (1, -1, -1, 0), (1, -1, 0, -1), (1, 0, -1, -1)]
E6 = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)]
ETA = Fr(1, 1000); DL = Fr(1, 50)
def adtests(t, name, smax):
    # B: reply lemma with x = p, s = q+r (adB8 cases A, B);  LH: x = q, s = p+r (case C, extremal q)
    D = 1-DL
    if name == 'B': return [Lin('adB', [(-t, 1, 1, 1), (smax, 0, -1, -1), (D, -1, -1, -1), (t-1-ETA, 1, 0, -1)]),
                            Lin('adBx', [(-1-ETA, 1, 1, 1), (t-1-ETA, 1, 0, -1)])]
    if name == 'LH': return [Lin('adC', [(-t, 1, 1, 1), (smax, -1, 0, -1), (D, -1, -1, -1), (t-1-ETA, 0, 1, -1)]),
                             Lin('adC2', [(-t, 1, 1, 1), (Fr(11, 20), -1, 0, -1), (D, -1, -1, -1), (t-1-ETA, 0, 1, -1), (-Fr(2, 5), 0, 1, 0)]),
                             Lin('adCx', [(-1-ETA, 1, 1, 1), (t-1-ETA, 0, 1, -1), (t, -1, 0, -1)])]
    return []
if __name__ == '__main__':
    t = Fr(int(sys.argv[1]), int(sys.argv[2])); pc = sys.argv[3]; mt = float(sys.argv[4]); md = float(sys.argv[5]); tl = float(sys.argv[6])
    b = Board(MASS, E6, 6, t, [3, 4, 5], 'stat8_lib_%s.pkl' % pc.replace(',',''))
    if not b.lib:
        for p in pickle.load(open('stat8_lib.pkl', 'rb')): b.add(p)
    for name in (pc.split(',')):
        P = from_ineqs(*pieces(t)[name]); print(name, len(P.V), 'vertices', flush=True)
        leaves, left = solve(P, b, lintests(t)+adtests(t, name, Fr(sys.argv[7])), mindiam=md, tl=tl, maxtime=mt)
        pickle.dump([(Q.V, Q.C) for Q in left], open('left8_%s_%s_%s.pkl' % (name, t.numerator, t.denominator), 'wb'))
        for Q in left[:60]: print('LEFT', [round(float(x), 4) for x in cent(Q)], 'diam', round(diam(Q), 3), 'nv', len(Q.V))
