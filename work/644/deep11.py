# Round 11: long CP-SAT on given (profile, reply) states: is the main-board value found by score11 (1 s) near optimal?
# usage: python deep11.py secs p,q,r:u1,u2,u3,v1,v2,v3 ...
import sys, farm
from gen9 import *
for a in sys.argv[2:]:
    x, y = a.split(':'); prof = [F(v) for v in x.split(',')]; v = [F(u) for u in y.split(',')]
    m = [max(0., float(ev(c, v))) for c in mass12(sizes(*prof))]; out = []
    for s in (5, 6):
        if s == 6:      # no request: static six rows of the original triple
            import stat8; w, pat, lb = farm.cps([float(prof[2]), float(prof[1]), float(prof[0])]+[float(z) for z in sizes(*prof)[3:]], stat8.E6, [3, 4, 5], 6, float(sys.argv[1]), N=400)
        else: w, pat, lb = farm.cps(m, E12, list(range(6, 12)), 5, float(sys.argv[1]), N=400)
        out.append((s, round(w, 4), round(lb, 4)))
    print(a, out, flush=True)
