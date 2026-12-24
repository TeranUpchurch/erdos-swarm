# request search with the constrained reply set (adv4c). usage: python one4c.py t p1,p2,p3 p0 secs [level]
import sys, time, random
from adv4 import masses
from adv4c import worst
t = float(sys.argv[1]); p = tuple(float(x) for x in sys.argv[2].split(',')); p0 = float(sys.argv[3]); secs = float(sys.argv[4])
lev = float(sys.argv[5]) if len(sys.argv) > 5 else t
lam = (2-t)/3; d = 2-t-2*p0 if p0 >= lam else t/2
m = masses(p); rng = random.Random(7); T0 = time.time(); n = 0
def rand_req():
    w = [rng.random()**rng.choice([1, 2, 4]) * rng.choice([0, 1, 1, 1]) for _ in range(6)]
    R = [0.0]*6; rest = t
    for _ in range(6):
        s = sum(w[a] for a in range(6) if R[a] < m[a]-1e-12)
        if s <= 0 or rest < 1e-12: break
        for a in range(6):
            if R[a] < m[a]-1e-12:
                x = min(m[a]-R[a], rest*w[a]/s); R[a] += x
        rest = t-sum(R)
    return R
while time.time()-T0 < secs:
    R = rand_req(); n += 1
    v, info = worst(p, R, t, p0, d, lev, tl=1.5)
    if v <= lev+1e-9:
        print('WIN', [round(x, 4) for x in R], 'after', n, round(time.time()-T0), flush=True); break
else:
    print('none in', n)
