# longer request search on one profile, broader random requests. usage: python one4.py t p1,p2,p3 secs level
import sys, time, random
from adv4 import masses
from search4 import passes, zreq
t = float(sys.argv[1]); p = tuple(float(x) for x in sys.argv[2].split(',')); secs = float(sys.argv[3]); lev = float(sys.argv[4])
m = masses(p); rng = random.Random(5); T0 = time.time(); n = 0
fails = []
def tryR(R):
    global n; n += 1
    # quick check of known failing replies first
    ok, g = passes(p, R, lev, tl=1.5)
    return ok, g
while time.time()-T0 < secs:
    # random request: Dirichlet over atoms with caps, total t
    w = [rng.random()**rng.choice([1, 2, 4]) for _ in range(6)]
    R = [0.0]*6; rest = t
    for _ in range(6):
        s = sum(w[a] for a in range(6) if R[a] < m[a]-1e-12)
        if s <= 0 or rest < 1e-12: break
        add = [rest*w[a]/s if R[a] < m[a]-1e-12 else 0 for a in range(6)]
        for a in range(6):
            x = min(m[a]-R[a], add[a]); R[a] += x; rest -= x
    ok, g = tryR(R)
    if ok:
        print('WIN', [round(x, 4) for x in R], 'after', n, round(time.time()-T0), flush=True); break
else:
    print('none in', n)
