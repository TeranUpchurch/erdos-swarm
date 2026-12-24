# Round 9: certificate trees for f(k,9) <= tau0 k + O(1).  usage: python cert9.py part tnum tden [maxtime]
#   part in prof_B, prof_LL, prof_LH, prof_HH, M1, N1, N2
import sys, pickle, os
from fractions import Fraction as Fr
import eng8
from eng8 import Board, solve, from_ineqs, cent, diam
import stat8, stat9, lemM9, lemN9
from adB8 import E5
part = sys.argv[1]; t = Fr(int(sys.argv[2]), int(sys.argv[3])); mt = float(sys.argv[4]) if len(sys.argv) > 4 else 200
USE_M2 = t < Fr(141, 200)
stat9.M2EXTRA = [(t-1+Fr(1, 50), 0, 1, -1), (-Fr(2, 5), 1, 0, 0)] if USE_M2 else [(-Fr(1), 0, 0, 0)]   # M2 band only below 0.705
tag = '%d_%d' % (t.numerator, t.denominator)
if part.startswith('prof_'):
    name = part[5:]
    bd = Board(stat8.MASS, stat8.E6, 6, t, [3, 4, 5], 'stat9_%s.pkl' % name)
    P = from_ineqs(*stat8.pieces(t)[name])
    tests = [L for L in stat9.lins(t, name) if L.name != 'M2' or USE_M2]
    leaves, left = solve(P, bd, tests, mindiam=0.003, tl=3, maxtime=mt)
else:
    if part == 'M1':
        P = lemM9.regionM(t, t/2, 1-2*t/3, 0, 1); bd = Board(lemM9.MASSM, E5, 5, t, [3, 5], 'lib9_M.pkl')
    elif part == 'N1':
        P = lemN9.region(t, 'N1'); bd = Board(lemM9.MASSM, E5, 5, t, [3, 5], 'lib9_N1_%d.pkl' % t.denominator)
    elif part == 'N2':
        lemN9.QLO = Fr(1, 5); lemN9.PLO = Fr(12, 25)
        P = lemN9.region(t, 'N2'); bd = Board(lemN9.mass2(t), lemN9.E2, 5, t, [3, 6, 7], 'lib9_N2_%s.pkl' % tag)
    elif part == 'M2':
        lemN9.M2BAND = Fr(1, 50)
        P = lemN9.region(t, 'M2'); bd = Board(lemN9.mass2(t), lemN9.E2, 5, t, [3, 6, 7], 'lib9_M2_%s.pkl' % tag)
    leaves, left = solve(P, bd, [], mindiam=0.002, tl=2, maxtime=mt)
out = {'name': part, 't': t, 'leaves': [(Q.path, test) for Q, test in leaves], 'left': [Q.path for Q in left]}
pickle.dump(out, open('cert9_%s_%s.pkl' % (part, tag), 'wb'))
print(part, 'leaves', len(leaves), 'left', len(left), flush=True)
for Q in left[:10]: print('LEFT', [round(float(x), 4) for x in cent(Q)], round(diam(Q), 4))
