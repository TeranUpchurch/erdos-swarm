# Static value over the region needed for bound t (r=9):
#  A: cube [0,lam]^3, lam=(2-t)/3 ; B: p in [lam,b], q,r <= 1-t/2-p/2, b = 1-2t/3.
# usage: python region.py tag t budget tl
import sys, random, time, glob, pickle
from lib import Lib, E6
tag, t, bud, tl = sys.argv[1], float(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4])
rng = random.Random(tag); lam = (2-t)/3; b = 1-2*t/3
L = Lib(6, E6, 6, 'lib6_r%s.pkl' % tag); L.newD = []
for g in glob.glob('lib6_*.pkl')+glob.glob('lm6_*.pkl')+glob.glob('rc6_*.pkl'):
    for p in pickle.load(open(g, 'rb')):
        if p not in L.key: L.key.add(p); L.pats.append(p)
L.reset(); T0 = time.time()
def mass(p):
    m = list(p)+[1-p[1]-p[2], 1-p[0]-p[2], 1-p[0]-p[1]]
    for i in range(3):
        if p[i] < 1e-9: m[3+i] = 0
    return m
pts = [(lam, lam, 0), (lam, lam, lam), (lam, lam, lam/2), (b, t/3, t/3), (b, t/3, 0), (b, t/3, t/6), (lam, 0, 0), (b, 0, 0), (lam, t/2, t/2), (lam, t/2, 0)]
def rnd():
    if rng.random() < .5:
        return tuple(sorted([rng.choice([lam, 0, rng.random()*lam, rng.random()*lam]) for _ in range(3)], reverse=True))
    p = rng.choice([lam, b, lam+rng.random()*(b-lam), lam+rng.random()*(b-lam)]); h = min(1-t/2-p/2, 2-t-2*p)
    return (p,)+tuple(sorted([rng.choice([h, h, 0, rng.random()*h]) for _ in range(2)], reverse=True))
bad = []; n = 0
while time.time()-T0 < bud:
    p = pts[n] if n < len(pts) else rnd(); n += 1
    v = L.query(mass(p), t, tl)[0]
    if v > t+1e-6: bad.append((v, p))
print('t', t, 'lam', round(lam, 4), 'b', round(b, 4), 'tested', n, 'bad', len(bad), 'pats', len(L.pats), flush=True)
out = []
bad.sort(key=lambda x: -x[0])
for v, p in bad:
    if time.time()-T0 > bud+25: break
    v = min(v, L.query(mass(p), t, 3)[0])
    if v > t+1e-6: out.append((round(v, 5), tuple(round(x, 4) for x in p)))
print('still bad', sorted(out, reverse=True)[:14]); L.save()
