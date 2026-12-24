# Tune the adaptive request R(p) for target T. usage: python tune.py T secs_per_point lib out.json "p,q,r" ...
import sys, random, time, json, os
from lib import Lib, E12
from ad5 import mass, replies
def norm(R, m, T, rng):
    R = [min(max(0, x), y) for x, y in zip(R, m)]; s = sum(R)
    if s > T: R = [x*T/s for x in R]
    sl = T-sum(R)
    for i in rng.sample(range(6), 6):
        a = min(sl, m[i]-R[i]); R[i] += a; sl -= a
    return R
def worst(L, m, R, T, stop, tl, rng, nm, hot, tl2=0):
    C = replies(m, R, rng, nm); w = 0; wf = None
    if hot: C.sort(key=lambda f: min(sum(abs(a-b) for a, b in zip(f, h)) for h in hot[-5:]))
    for f in C:
        g = list(f)+[max(0, a-b) for a, b in zip(m, f)]
        v = L.query(g, T, tl, maxlp=40)[0]
        if v >= stop and tl2: v = min(v, L.query(g, T, tl2, maxlp=40)[0])
        if v > w: w, wf = v, f
        if v >= stop-1e-7: hot.append(f); break
    return w, wf
def tune(L, p, T, secs, rng, warm=()):
    m = mass(p); hot = []; best = 9; bR = None; t0 = time.time(); n = 0
    seeds = [list(w) for w in warm]+[[m[0]/2, m[1]*a, m[2]*b, m[0]+m[3], 0, 0] for a, b in ((1, 1), (.5, 1), (.3, 1), (0, 1), (.5, .5))]
    while time.time()-t0 < secs:
        if n < len(seeds): R = seeds[n]; s = T-R[0]-R[1]-R[2]; R[3] = max(0, min(R[3], s))
        else:
            R = list(bR); a, b = rng.sample(range(6), 2); e = min(rng.choice([.01, .02, .04, .08, .15]), R[a]); R[a] -= e; R[b] += e
        n += 1; R = norm(R, m, T, rng)
        v, f = worst(L, m, R, T, best, .08, rng, 0, hot, .25)
        if v < best-1e-7: best, bR = v, R
        if best <= T+1e-6:
            v, f = worst(L, m, bR, T, T+1e-5, .15, rng, 20, hot, .8)
            if v <= T+1e-6: return v, bR, None, n
            best = max(best, v)
            if time.time()-t0 > secs/2: break
    v, f = worst(L, m, bR, T, 9, .1, rng, 5, hot)
    return v, bR, f, n
if __name__ == '__main__':
    T, secs = float(sys.argv[1]), float(sys.argv[2]); rng = random.Random(3)
    L = Lib(12, E12, 5, sys.argv[3]); L.newD = []; out = []; warm = []
    for q in sys.argv[5:]:
        p = tuple(map(float, q.split(','))); v, R, f, n = tune(L, p, T, secs, rng, warm[-2:])
        print(p, '%.4f' % v, 'WIN' if v <= T+1e-6 else 'bad', 'R', [round(x, 3) for x in R], 'f', f and [round(x, 3) for x in f], n, len(L.pats), flush=True)
        out.append((p, v, R)); warm.append(R)
    L.save(); json.dump(out, open(sys.argv[4], 'w'))
