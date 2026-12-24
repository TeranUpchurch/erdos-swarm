# static six-row values (CP-SAT, 3 workers) at profiles:  python st12.py tl p,q,r ...
import sys, os
from s11 import *
import farm
print('cores', os.cpu_count())
b = Bd([tuple(Fr(x) for x in m) for m in stat8.MASS], stat8.E6, range(3), 6, Fr(277, 400), libS(), 'static')
for z in sys.argv[2:]:
    p, q, r = [float(Fr(x)) for x in z.split(',')]; w, pat, lb = farm.cps([r, q, p, 1-p-q, 1-p-r, 1-q-r], stat8.E6, [3, 4, 5], 6, float(sys.argv[1]), N=1000); print(z, 'static <= %.4f' % w, 'lb %.4f' % lb, flush=True)
    f0 = [sum(1 << (S if isinstance(S, int) else sum(1 << j for j in S)) for S in x) if x else 1 << 63 for x in pat]; full = 1 << 63; got = []
    for _ in range(6): got.append(tuple(extend([x | full for x in f0], b.nb, 6, b.rng)))
    P = [float(Fr(x)) for x in z.split(',')]; m = np.array([P[2], P[1], P[0], 1-P[0]-P[1], 1-P[0]-P[2], 1-P[1]-P[2]]); ids = [b.add(g) for g in got]; print('   as pattern at .6925:', [b.lp(i, m, (z, i)) for i in ids], flush=True)
    old = pickle.load(open('c11S.pkl', 'rb')); pickle.dump(list(dict.fromkeys(got+old))[:500], open('c11S.pkl', 'wb'))
