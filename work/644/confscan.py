# Scan region K = {p<=1/3, q,r<=2/3-p/2, q+r<=1}: confined adversary sub-masses of total 5/3. usage: python confscan.py seed budget tl
import sys, random, time
from cov import static, E6, triple
seed, bud, tl = int(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3])
rng = random.Random(seed); T0 = time.time(); res = []; n = 0
while time.time()-T0 < bud:
    p = rng.choice([1/3, 1/3, 1/4, 1/6, 0, rng.random()/3])
    lim = 2/3-p/2; q = rng.choice([lim, lim, rng.random()*lim]); r = rng.choice([min(1-q, lim), rng.random()*min(1-q, lim)])
    m = triple((p, q, r));
    if min(m) < -1e-9: continue
    m = [max(0, x) for x in m]; exc = sum(m)-5/3; o = list(range(6)); rng.shuffle(o); mm = m[:]
    for a in o:
        d = min(mm[a], exc) * rng.choice([1, 1, .5]); mm[a] -= d; exc -= d
    for a in o:
        d = min(mm[a], exc); mm[a] -= d; exc -= d
    n += 1
    v = static(mm, E6, 6, target=2/3, tl=tl, seed=n)[0]
    if v > 2/3+1e-6: res.append((v, [round(x, 4) for x in (p, q, r)], mm))
res.sort(key=lambda z: -z[0]); print('tested', n, 'unresolved', len(res), flush=True)
for v, p, mm in res[:6]:
    v2 = min(static(mm, E6, 6, target=2/3, tl=3, seed=1000+i)[0] for i in range(2))
    print(round(v, 4), round(v2, 5), p, [round(x, 4) for x in mm], flush=True)
