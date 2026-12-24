# Confined scan of region K with a growing pattern library (s=6, 6 atoms). usage: python conf2.py seed budget tl
import sys, random, time
from lib import Lib, E6
from cov import triple
seed, bud, tl = int(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3])
rng = random.Random(seed); T0 = time.time(); L = Lib(6, E6, 6, 'lib6_%d.pkl' % seed); L.newD = []
print('start pats', len(L.pats)); bad = []; n = 0
def sample():
    while True:
        p = rng.choice([1/3, 1/3, 1/4, 1/6, 0, rng.random()/3]); lim = 2/3-p/2
        q = rng.choice([lim, lim, rng.random()*lim]); r = rng.choice([min(1-q, lim), rng.random()*min(1-q, lim)])
        m = triple((p, q, r))
        if min(m) < -1e-9: continue
        m = [max(0, x) for x in m]; exc = sum(m)-5/3; o = list(range(6)); rng.shuffle(o)
        for f in (rng.choice([.5, 1]), 1):
            for a in o: d = min(m[a], exc)*f; m[a] -= d; exc -= d
        return (p, q, r), m
while time.time()-T0 < bud:
    p, m = sample(); n += 1
    v = L.query(m, 2/3, tl)[0]
    if v > 2/3+1e-6: bad.append((p, m))
print('tested', n, 'unres', len(bad), 'pats', len(L.pats), 'lps', L.lps, 'lp/s', L.lps/(time.time()-T0), flush=True)
out = []
for p, m in bad:
    v = L.query(m, 2/3, 1.0)[0]
    if v > 2/3+1e-6: out.append((v, p, m))
    if time.time()-T0 > bud+25: break
out.sort(key=lambda z: -z[0]); print('still', len(out))
for v, p, m in out[:6]: print(round(v, 5), [round(x, 4) for x in p], [round(x, 4) for x in m])
L.save()
