# search over the request R for one adaptive 4th member + 5 rows; compare with 6 static rows.
# usage: python search4.py t secs_per_profile  p1,p2,p3 [p1,p2,p3 ...]
# worst(): a request "passes level c" if every maximal reply has a 5-row cover with max load <= c (CP-SAT feasibility).
import sys, time, random
from adv4 import masses, vertices, E12
from ex4 import solve
E6 = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)]
def static6(p, t, tl=5):
    m = masses(p)
    return solve(m, E6, 6, tl=tl, target=t+0.05)[0]
def passes(p, R, c, tl=2.0, order=None):
    """True/False and failing reply"""
    m = masses(p); u = [max(0.0, m[a]-R[a]) for a in range(6)]
    vs = vertices(u)
    if order: vs.sort(key=order)
    for g in vs:
        mm = [m[a]-g[a] for a in range(6)] + list(g)
        v = solve(mm, E12, 5, tl=tl, target=c)[0]
        if v is None: return False, g
    return True, None
def exact_worst(p, R, tl=4.0):
    m = masses(p); u = [max(0.0, m[a]-R[a]) for a in range(6)]; w = (0, None)
    for g in vertices(u):
        mm = [m[a]-g[a] for a in range(6)] + list(g)
        v = solve(mm, E12, 5, tl=tl)[0] or 9
        if v > w[0]: w = (v, g)
    return w
def proj(R, m, t):
    R = [min(max(0.0, x), m[a]) for a, x in enumerate(R)]
    s = sum(R)
    if s > t: R = [x*t/s for x in R]
    return R
def zreq(p, t, split):
    m = masses(p); R = list(p)+[0, 0, 0]
    if sum(R) > t:
        return [x*t/sum(R) for x in R]
    rest = t-sum(R)
    for a in range(3): R[3+a] = min(m[3+a], rest*split[a])
    return R
def run(p, t, secs, rng, level):
    """find a request passing 'level' (default t). returns R or None"""
    m = masses(p); T0 = time.time()
    cands = [zreq(p, t, s) for s in ([0, 0, 1], [0, 1, 0], [1, 0, 0], [1/3]*3, [0, .5, .5], [.5, 0, .5], [.5, .5, 0])]
    fails = []
    for R in cands:
        ok, g = passes(p, R, level)
        if ok: return R, fails
        fails.append(g)
    while time.time()-T0 < secs:
        R = list(rng.choice(cands)); k = rng.choice([1, 2, 2, 3])
        for _ in range(k):
            a = rng.randrange(6); b = rng.randrange(6); d = rng.choice([.01, .02, .05, .1, .2])*rng.choice([1, -1])
            R[a] += d; R[b] -= d
        R = proj(R, m, t)
        if sum(R) < t-1e-9:
            a = rng.randrange(6); R[a] = min(m[a], R[a]+t-sum(R))
        # test known failing replies first
        ok, g = passes(p, R, level)
        if ok: return R, fails
    return None, fails
if __name__ == '__main__':
    t = float(sys.argv[1]); secs = float(sys.argv[2]); rng = random.Random(0)
    for q in sys.argv[3:]:
        p = tuple(float(x) for x in q.split(','))
        t0 = time.time()
        s6 = static6(p, t)
        if s6 is not None and s6 <= t+1e-9:
            print(q, 'static6 wins', s6, flush=True); continue
        R, f = run(p, t, secs, rng, t)
        print(q, 'static6', s6, 'adapt', 'WIN R=' + str([round(x, 3) for x in R]) if R else 'no request found', round(time.time()-t0, 1), flush=True)
