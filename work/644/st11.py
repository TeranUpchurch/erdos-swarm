# exact-ish 5-row value at (profile, reply state).  usage: st11.py secs p,q,r u1,u2,u3,v1,v2,v3 [...]
import sys, random
from gen10 import *
secs = float(sys.argv[1])
for a, b in zip(sys.argv[2::2], sys.argv[3::2]):
    prof = tuple(F(x) for x in a.split(',')); z = [F(x) for x in b.split(',')]; m = [max(0., float(ev(c, z))) for c in mass12(sizes(*prof))]
    for sd in (1, 2):
        L = LB.Lib(12, E12, 5, None); L.rng = random.Random(sd); v, bi, sol = L.query(m, 0.6, secs)
        print(a, b, 'seed', sd, 'value <= %.4f' % v, 'lps', L.lps, flush=True)
    names = ['P1G', 'P2G', 'P3G', 'P1', 'P2', 'P3', 'Q1G', 'Q2G', 'Q3G', 'Q1', 'Q2', 'Q3']
    print(' masses', {n: round(x, 3) for n, x in zip(names, m) if x > 0}); print(' sol', sol if not hasattr(sol, 'items') else {names[k[0]]+format(k[1], '05b'): round(x, 3) for k, x in sol.items() if x > 1e-6}, flush=True)
