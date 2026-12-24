# One adaptive row R then 5 static rows, on the anchor profile (p,q,r). Local search over R; reply = vertices of the polytope + mixtures.
# HEURISTIC (vertices only). usage: python ad5.py budget "p,q,r" [...]
import sys, time, random, os
from lib import Lib, E12
from adv1 import vertices
def mass(p):
    m = list(p)+[1-p[1]-p[2], 1-p[0]-p[2], 1-p[0]-p[1]]
    for i in range(3):
        if p[i] < 1e-9: m[3+i] = 0
    return m
def replies(m, R, rng, extra=0):
    cap = [max(0, a-b) for a, b in zip(m, R)]; V = vertices(cap, 1.0); out = list(V)
    for _ in range(extra):
        k = rng.choice([2, 2, 3, 4]); c = [rng.choice(V) for _ in range(k)]; w = [rng.random()+.1 for _ in c]; s = sum(w)
        out.append(tuple(sum(x*v[i] for x, v in zip(w, c))/s for i in range(6)))
    return out
def value(L, m, R, stop, tl, rng, extra, hot):
    w = 0; wf = None
    C = replies(m, R, rng, extra)
    if hot: C.sort(key=lambda f: min(sum(abs(a-b) for a, b in zip(f, h)) for h in hot[-6:]))
    for f in C:
        g = list(f)+[max(0, a-b) for a, b in zip(m, f)]
        v = L.query(g, max(w, stop-.03), tl, maxlp=25)[0]
        if v > w: w, wf = v, f
        if w >= stop-1e-6: hot.append(wf); break
    return w, wf
if __name__ == '__main__':
    bud = float(sys.argv[1]); T0 = time.time()
    P = [tuple(float(x) for x in q.split(',')) for q in sys.argv[2:]]
    for ip, p in enumerate(P):
        rng = random.Random(1); L = Lib(12, E12, 5, 'l5_%d.pkl' % (round(p[0]*1000))); L.newD = []
        m = mass(p); T = float(os.environ.get('T', '.70')); best = 9; bR = None; hot = []; n = 0; t0 = time.time()
        seeds = [[m[0]/2, 0, 0, m[3]/3, 0, 0], [m[0]/2, m[1], m[2], m[3]/3, 0, 0], [m[0]/3, m[1], m[2], 0, .1, .1], [m[0]/2, m[1]/2, m[2], m[3]/3, m[4]/3, 0]]
        while time.time()-t0 < bud/len(P):
            if n < len(seeds): R = seeds[n]
            elif rng.random() < .25 or bR is None: R = [rng.choice([0, 1/3, .5, 1, rng.random()])*x for x in m]
            else:
                R = list(bR); a, b = rng.sample(range(6), 2); e = rng.choice([.02, .05, .1, .2]); e = min(e, R[a]); R[a] -= e; R[b] += e
            n += 1; s = sum(R)
            if s > T: R = [x*T/s for x in R]
            R = [min(x, y) for x, y in zip(R, m)]
            sl = T-sum(R)
            for i in rng.sample(range(6), 6):
                a = min(sl, m[i]-R[i]); R[i] += a; sl -= a
            v, f = value(L, m, R, best, .25, rng, 0, hot)
            if v < best-1e-6:
                best, bR, bf = v, R, f
        v, f = value(L, m, bR, 9, .5, rng, 25, hot)
        print(p, 'best vertices %.4f' % best, 'with mixtures %.4f' % v, 'R', [round(x, 3) for x in bR], 'worst f', [round(x, 3) for x in f], 'tried', n, 'pats', len(L.pats), flush=True)
        L.save()
