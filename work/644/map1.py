# For each profile, try several requests R; report worst adaptive value for each. usage: python map1.py tl budget profile...
import sys, time
from fractions import Fraction as Fr
from cov import static, triple, E6
from adv1 import worst
tl = float(sys.argv[1]); bud = float(sys.argv[2]); T0 = time.time()
def reqs(p):
    t = 2/3; a, b, c = p; q = triple(p); out = []
    def add(*r):
        r = [min(x, m) for x, m in zip(r, q)]
        if r not in out: out.append(r)
    add(1/3, 1/3, 0, 0, 0, 0)
    add(1/3, 0, 1/3, 0, 0, 0)
    add(t-b, b, 0, 0, 0, 0)
    add(1/3, 1/6, 1/6, 0, 0, 0)
    add(2/9, 2/9, 2/9, 0, 0, 0)
    add(1/3, 0, 0, 1/3, 0, 0)
    add(1/3, 1/6, 0, 1/6, 0, 0)
    add(a, 0, 0, t-a, 0, 0)
    return [r for r in out if sum(r) > t-0.01 or True]
for q in sys.argv[3:]:
    p = [float(Fr(x)) for x in q.split(',')]; ok = False
    st = static(triple(p), E6, 6, target=2/3, tl=tl)[0]
    line = []
    if st > 2/3+1e-6:
        for R in reqs(p):
            if time.time()-T0 > bud: break
            w = worst(triple(p), E6, R, 5, tl, extra=6)
            line.append(([round(x, 3) for x in R], round(w[0], 4), [round(x, 3) for x in w[1]]))
            if w[0] <= 2/3+1e-6: ok = True; break
    print(q, 'static', round(st, 4), 'WIN' if ok or st <= 2/3+1e-6 else 'no', flush=True)
    for l in (line[-1:] if ok else line): print('     ', *l, flush=True)
