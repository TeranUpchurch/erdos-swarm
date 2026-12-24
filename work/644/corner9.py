# Round 9: HH corner (t/2, h(t/2), r~0.375) at t = 0.70: exact cuts (CUTSLACK 0) + optimising static finder.
import sys, pickle
from fractions import Fraction as Fr
import eng8
from eng8 import *
eng8.CUTSLACK = Fr(0)
import stat8
from stat9b import SB
t = Fr(7, 10); H = Fr(1, 2)
b = SB(stat8.MASS, stat8.E6, 6, t, [3, 4, 5], 'stat9_HHc.pkl'); b.done = set(); b.log = []
e = Fr(sys.argv[1]) if len(sys.argv) > 1 else Fr(1, 50)
# cell around the corner: p in [t/2, t/2+e], q in [h(p)-e, h(p)], r in [p, q]
from stpt9 import static
class SB2(SB):
    def find(b, zs, tl=5.0, **kw):
        got = None
        for z in zs:
            key = tuple(round(float(x), 6) for x in z)
            if key in b.done: continue
            b.done.add(key)
            for N in (400, 800):
                v, pat = static([float(x) for x in z], tl, N=N)
                if pat is None: continue
                pat = b.add(pat); b.log.append((key, N, v))
                if got is None and b.lp(pat, zs[0])[0]: got = pat
        return got, False
b.__class__ = SB2
for z in [(0.35, 0.475, 0.375), (0.35, 0.475, 0.37), (0.35, 0.475, 0.38), (0.35125, 0.474375, 0.375), (0.35, 0.47375, 0.375)]:
    for N in (400, 800, 1600):
        v, pat = static(z, 8, N=N)
        if pat: b.add(pat)
print('seeded', len(b.lib), flush=True)
P = from_ineqs([t/2, t/2, t/2], [t/2+e, 1, 1], [(1-t/2, -H, -1, 0), (-(1-t/2)+e, H, 1, 0), (0, -1, 0, 1), (0, 0, 1, -1)])
leaves, left = solve(P, b, [], mindiam=0.0002, tl=6, maxtime=float(sys.argv[2]) if len(sys.argv) > 2 else 100)
print('finds', b.log[:20])
for Q in left[:10]: print('LEFT', [round(float(x), 5) for x in cent(Q)], 'diam', round(diam(Q), 5), 'nv', len(Q.V))
