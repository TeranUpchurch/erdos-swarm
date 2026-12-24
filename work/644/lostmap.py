# Which triples are LOST against a confined adversary (S of size 5/3 inside the union, replies = complements in S)?
# grid 1/12, sorted profiles. usage: python lostmap.py part nparts budget tl     (resumable; results in lost_<part>.json)
import sys, json, os, time, random, glob, pickle, itertools
from lib import Lib, E6
part, np_, bud, tl = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4])
T0 = time.time(); N = 12; fn = 'lost_%d.json' % part
res = json.load(open(fn)) if os.path.exists(fn) else {}
L = Lib(6, E6, 6, 'lm6_%d.pkl' % part); L.newD = []
for g in glob.glob('lib6_*.pkl')+glob.glob('lm6_*.pkl'):
    for p in pickle.load(open(g, 'rb')):
        if p not in L.key: L.key.add(p); L.pats.append(p)
L.reset()
tr = [(a, b, c) for a in range(N+1) for b in range(a, N+1) for c in range(b, 9) if b+c <= N and 36-(a+b+c) >= 20]
tr = [t for i, t in enumerate(tr) if i % np_ == part]
def subs(t):
    a, b, c = t; m = [a, b, c, N-b-c, N-a-c, N-a-b]; exc = sum(m)-20; out = set()
    for o in itertools.permutations(range(6)):
        f = m[:]; e = exc
        for x in o: d = min(f[x], e); f[x] -= d; e -= d
        out.add(tuple(f))
    out = sorted(out);
    ctr = tuple(sum(x[i] for x in out)/len(out) for i in range(6))
    return [ctr]+out
for t in tr:
    k = ','.join(map(str, t))
    if k in res and res[k][0] <= 2/3+1e-6: continue
    if time.time()-T0 > bud: break
    w = (0, None)
    for m in subs(t):
        v = L.query([x/N for x in m], 2/3, tl)[0]
        if v > 2/3+1e-6: v = L.query([x/N for x in m], 2/3, tl*4)[0]
        if v > w[0]: w = (v, m)
    if k not in res or w[0] < res[k][0]: res[k] = w
json.dump(res, open(fn, 'w')); L.save()
print('done', len(res), 'of', len(tr), 'pats', len(L.pats)); print({k: round(v[0], 4) for k, v in res.items() if v[0] > 2/3+1e-6})
