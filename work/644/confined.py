# Confined adversary: sub-masses of total 5/3; static value (upper bound by search) = true game value for that adversary.
# usage: python confined.py tl  m1,..,m6 (masses of P1 P2 P3 Q1 Q2 Q3 in units given by first arg after tl)
import sys
from cov import static, E6
tl = float(sys.argv[1]); U = float(sys.argv[2])
for q in sys.argv[3:]:
    m = [float(x)/U for x in q.split(',')]
    best = 9
    for sd in range(4):
        r = static(m, E6, 6, target=2/3, tl=tl/4, seed=sd)
        if r[0] < best: best, b = r[0], r
        if best < 2/3+1e-6: break
    print(q, 'tot', round(sum(m), 4), 'val', round(best, 5), flush=True)
