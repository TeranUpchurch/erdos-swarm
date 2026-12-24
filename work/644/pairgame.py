# Opening pair |E1 cap E2| = p (units 1/12, k=12, t=8). For a request R=(x,y,z) on (P,Q1,Q2) look for a reply E3 and a confined
# universe S (|S|=20, all later replies = complements in S) whose static value exceeds 2/3.  A hit means: R loses.
# usage: python pairgame.py tag p budget_per_R tl "x,y,z" ...
import sys, random, time
from cube import cube_lib, refine
tag, p, bud, tl = sys.argv[1], float(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4])
L = cube_lib(3, tag=tag); rng = random.Random(hash(tag) % 1000); T = 2/3
names = ['0', '1', '2', '12', '3', '13', '23', '123']
for a in sys.argv[5:]:
    x, y, z = map(float, a.split(',')); t0 = time.time(); worst = (0, None); n = 0; seen = set()
    while time.time()-t0 < bud:
        # cells for m=2: 0:outside(big) 1:Q1 2:Q2 3:P
        cap = [12, 12-p-y, 12-p-z, p-x]; e = 12; F = [0]*4; o = [0, 1, 2, 3]; rng.shuffle(o)
        if rng.random() < .8: o.remove(0); o.append(0)
        for i in o:
            d = min(cap[i], e)
            if rng.random() < .25: d = rng.randint(0, int(d))
            F[i] = d; e -= d
        F[0] += e
        cells = refine([12+F[0], 12-p, 12-p, p], F, 4)
        cells[0] = rng.choice([0, 0, 0, 1, 2, 4, 6]) if F[3] > 0 else 0
        exc = sum(cells)-20
        if exc < 0: cells[0] -= exc; exc = 0
        o = list(range(8)); rng.shuffle(o)
        for f in (rng.choice([1, 1, .5]), 1):
            for i in o: d = min(cells[i], exc)*f; cells[i] -= d; exc -= d
        k = tuple(cells)
        if k in seen: continue
        seen.add(k); n += 1; m = [c/12 for c in cells]
        v = L.query(m, T, tl)[0]
        if v > T+1e-6: v = L.query(m, T, 6*tl)[0]
        if v > T+.002: v = L.query(m, T, 6)[0]
        if v > worst[0]: worst = (v, F, {names[i]: round(c, 2) for i, c in enumerate(cells) if c > 0})
        if v > T+.002: break
    print(a, 'LOST?' if worst[0] > T+.002 else 'survives', 'n', n, round(worst[0], 5), worst[1:], 'pats', len(L.pats), flush=True)
L.save()
