# Round 9: profile map with a better static pattern finder (minimise the max load at the cell centre; 3 CP-SAT workers).
# usage: python stat9b.py tnum tden piece maxtime mindiam tl [plo phi]
import sys, pickle, os, time
from fractions import Fraction as Fr
from eng8 import *
import stat8, stat9
from stpt9 import static
class SB(Board):
    def find(b, zs, tl=5.0, **kw):
        z = zs[0]; key = tuple(round(float(x), 3) for x in z)
        if key in b.done: return None, False
        b.done.add(key); v, pat = static(z, tl)
        if pat is None: return None, False
        b.log.append((key, round(v, 4)))
        pat = b.add(pat)
        return (pat, False) if b.lp(pat, z)[0] else (None, False)
if __name__ == '__main__':
    t = Fr(int(sys.argv[1]), int(sys.argv[2])); name = sys.argv[3]; mt, md, tl = map(float, sys.argv[4:7])
    b = SB(stat8.MASS, stat8.E6, 6, t, [3, 4, 5], 'stat9_%s.pkl' % name); b.done = set(); b.log = []
    if os.path.exists('stat9_pts.pkl'):
        for p in pickle.load(open('stat9_pts.pkl', 'rb')): b.add(p)
    lo, hi, cs = stat8.pieces(t)[name]
    P = from_ineqs(lo, hi, cs); L = stat9.lins(t, name)
    if len(sys.argv) > 8:
        P = cut(P, (-Fr(sys.argv[7]), 1, 0, 0)); P = P and cut(P, (Fr(sys.argv[8]), -1, 0, 0))
    leaves, left = solve(P, b, L, mindiam=md, tl=tl, maxtime=mt)
    vol = {}
    pickle.dump([Q.V for Q in left], open('left9_%s_%s_%s.pkl' % (name, t.numerator, t.denominator), 'wb'))
    print('leaf types', [x if isinstance(x, str) else 'S' for _, x in leaves]); print('finds', b.log)
    for Q in sorted(left, key=diam)[::-1][:10]: print('LEFT', [round(float(x), 4) for x in cent(Q)], 'diam', round(diam(Q), 3), 'nv', len(Q.V))
