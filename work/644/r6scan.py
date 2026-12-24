# Round 6: static value on the rigorous region R(t,b) = cube[0,lam]^3  U  {p in [lam,b], q,r <= h(p)=1-t/2-p/2}
# usage: python r6scan.py t b secs   (upper bounds by cov/lib local search)
import sys, random, time, glob, pickle
from lib import Lib, E6
t, b, bud = float(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3])
lam = (2-t)/3
L = Lib(6, E6, 6, None); L.newD = []
for g in glob.glob('lib6_*.pkl')+glob.glob('lm6_*.pkl')+glob.glob('rc6_*.pkl'):
    for p in pickle.load(open(g, 'rb')):
        if p not in L.key: L.key.add(p); L.pats.append(p)
L.reset()
def mass(p):
    m = list(p)+[1-p[1]-p[2], 1-p[0]-p[2], 1-p[0]-p[1]]
    for i in range(3):
        if p[i] < 1e-9: m[3+i] = 0
    return m
rng = random.Random(1)
pts = []
for p in [lam, (lam+b)/2, b]:
    h = 1-t/2-p/2
    for q in [0, h/2, h, min(h, 2-t-2*p) if 2-t-2*p > 0 else 0]:
        for r in [0, q/2, q]:
            pts.append((p, q, r))
pts += [(lam, lam, 0), (lam, lam, lam), (lam, lam, lam/2), (lam, 0, 0)]
T0 = time.time(); res = []
for p in pts:
    v = L.query(mass(p), t, 2.0)[0]; res.append((round(v, 4), tuple(round(x, 4) for x in p)))
while time.time()-T0 < bud:
    p = rng.uniform(lam, b); h = 1-t/2-p/2
    q = rng.choice([h, rng.uniform(0, h)]); r = rng.choice([0, q, rng.uniform(0, q)])
    v = L.query(mass((p, q, r)), t, 1.0)[0]; res.append((round(v, 4), (round(p, 4), round(q, 4), round(r, 4))))
res.sort(reverse=True)
print('t', t, 'b', b, 'lam', round(lam, 4), 'n', len(res), 'worst', res[:8], flush=True)
