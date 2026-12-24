# Round 9 profile tests: static 6 rows + K1/K2 + new reply lemmas (linear conditions on the profile (p,q,r)).
#  N1 (B, LL): q >= 1/20, r <= p+t-1.        M1 (all): q >= 1-t, r <= q+t-1.
#  N2 (B):     q >= 1/5, p >= 12/25, r >= p+t-1.   M2 (LH): r >= q+t-1.
import sys, pickle, os
from fractions import Fraction as Fr
from eng8 import *
import stat8
M2EXTRA = [(-Fr(1, 1), 0, 0, 0)] if os.environ.get('NOM2') else []
def lins(t, name):
    out = [Lin('M1', [(t-1, 0, 1, -1), (t-1, 0, 1, 0)])]
    if name in ('B', 'LL'): out.append(Lin('N1', [(t-1, 1, 0, -1), (-Fr(1, 20), 0, 1, 0)]))
    if name == 'B': out.append(Lin('N2', [(-Fr(1, 5), 0, 1, 0), (-Fr(12, 25), 1, 0, 0), (1-t, -1, 0, 1)]))
    if name == 'LH': out.append(Lin('M2', [(1-t, 0, -1, 1)]+M2EXTRA))
    return out+stat8.lintests(t)
if __name__ == '__main__':
    t = Fr(int(sys.argv[1]), int(sys.argv[2])); mt = float(sys.argv[4]); md = float(sys.argv[5]); tl = float(sys.argv[6])
    for name in sys.argv[3].split(','):
        lib = 'stat9_%s.pkl' % name; b = Board(stat8.MASS, stat8.E6, 6, t, [3, 4, 5], lib)
        if not b.lib:
            for p in pickle.load(open('stat8_lib_cert.pkl', 'rb')): b.add(p)
        P = from_ineqs(*stat8.pieces(t)[name]); print(name, len(P.V), 'vertices', flush=True)
        leaves, left = solve(P, b, lins(t, name), mindiam=md, tl=tl, maxtime=mt)
        for Q in left[:14]: print('LEFT', [round(float(x), 4) for x in cent(Q)], 'diam', round(diam(Q), 3), 'nv', len(Q.V))
