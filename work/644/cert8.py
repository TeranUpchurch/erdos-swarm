# Round 8: produce the certificate trees.  usage: python cert8.py part [tnum tden dlnum dlden]
#   part = prof or a job index 0..4.  Default t = 71/100, delta = 1/50 (the certified Theorem L).
import sys, pickle
from fractions import Fraction as Fr
import eng8
from eng8 import Board, solve, from_ineqs
import stat8, adB8
t = Fr(71, 100); dl = Fr(1, 50)
if len(sys.argv) > 2: t = Fr(int(sys.argv[2]), int(sys.argv[3])); dl = Fr(int(sys.argv[4]), int(sys.argv[5]))
stat8.DL = dl
b = 1-2*t/3; lam = (2-t)/3; tag = '' if (t, dl) == (Fr(71, 100), Fr(1, 50)) else '_%d_%d' % (t.numerator, t.denominator)
JOBS = [('A', Fr(1, 2), b, Fr(1, 2)), ('A', lam, Fr(1, 2), Fr(1, 2)), ('B', lam, Fr(1, 2), Fr(3, 5)),
        ('C', t/2, 1-3*t/4, Fr(1, 2)), ('C', Fr(2, 5), 1-3*t/4, Fr(11, 20))]
def dump(name, leaves, left, extra):
    out = {'name': name, 't': t, 'dl': dl, 'leaves': [(P.path, test) for P, test in leaves], 'left': [P.path for P in left], 'extra': extra}
    pickle.dump(out, open('cert8_%s%s.pkl' % (name, tag), 'wb'))
    print(name, 'leaves', len(leaves), 'left', len(left), flush=True)
part = sys.argv[1]
if part == 'prof':
    bd = Board(stat8.MASS, stat8.E6, 6, t, [3, 4, 5], 'stat8_lib_cert.pkl')
    for name in ['B', 'LL', 'LH', 'HH']:
        P = from_ineqs(*stat8.pieces(t)[name])
        leaves, left = solve(P, bd, stat8.lintests(t)+stat8.adtests(t, name, Fr(1, 2)), mindiam=0.003, tl=3, maxtime=120)
        dump('prof_'+name, leaves, left, None)
        for Q in left[:10]: print('LEFT', [round(float(x), 4) for x in eng8.cent(Q)], round(eng8.diam(Q), 3))
else:
    j = int(part); case, plo, phi, smax = JOBS[j]
    P = adB8.region(t, case, plo, phi, smax, dl)
    bd = Board(adB8.MASS5, adB8.E5, 5, t, [3, 5], 'adB8_lib%s_%d_%d.pkl' % (case, t.numerator, t.denominator))
    leaves, left = solve(P, bd, [], mindiam=0.002, tl=2, maxtime=250)
    dump('rep%d' % j, leaves, left, JOBS[j])
