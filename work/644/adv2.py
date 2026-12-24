# Multi-step adaptive heuristic game value for r=9 from a triple. Requests are taken from rows of good static solutions.
# usage: python adv2.py depth budget_seconds profile [seed]
import sys, time, random
from fractions import Fraction as Fr
from cov import static, triple, E6
T = 2/3; EPS = 2e-6
TL = {6: 4.0, 5: 1.5, 4: .5, 3: .25}
def prune(mass, edges):
    """drop dead atoms, merge twins"""
    n = len(mass); nb = [set() for _ in range(n)]
    for a, b in edges:
        if mass[a] > 1e-7 and mass[b] > 1e-7: nb[a].add(b); nb[b].add(a)
    groups = {}
    for a in range(n):
        if nb[a]: groups.setdefault(frozenset(nb[a]), []).append(a)
    rep = {}
    ms = []
    for i, (k, g) in enumerate(groups.items()):
        ms.append(sum(mass[a] for a in g))
        for a in g: rep[a] = i
    es = {tuple(sorted((rep[a], rep[b]))) for a in range(n) for b in nb[a]}
    return ms, sorted(es)
def split(mass, edges, F):
    n = len(mass)
    m2 = [F[a] for a in range(n)] + [mass[a]-F[a] for a in range(n)]
    e2 = []
    for a, b in edges: e2 += [(a, b), (a, b+n), (b, a+n)]
    return prune(m2, e2)
def greedy(cap, order, tot=1.0):
    f = [0]*len(cap)
    for a in order: f[a] = min(cap[a], tot); tot -= f[a]
    return tuple(round(x, 9) for x in f)
def replies(mass, R, rng, m):
    cap = [max(0, a-b) for a, b in zip(mass, R)]; n = len(cap)
    if sum(cap) <= 1: return [tuple(cap)]
    out = []
    for _ in range(m*4):
        o = list(range(n)); rng.shuffle(o); f = greedy(cap, o)
        if f not in out: out.append(f)
        if len(out) >= m: break
    c = tuple(sum(f[i] for f in out)/len(out) for i in range(n))
    mids = [tuple((x+y)/2 for x, y in zip(out[i], out[-1-i])) for i in range(min(3, len(out)//2))]
    return [c]+out+mids
def requests(mass, sol, s, rng, m):
    rows = []
    for j in range(s):
        r = [0]*len(mass)
        for a, S, x in sol:
            if S >> j & 1: r[a] += x
        L = sum(r)
        if L > T: r = [x*T/L for x in r]
        elif L > 0:   # fill
            free = T-L; o = list(range(len(mass))); rng.shuffle(o)
            for a in o:
                d = min(free, mass[a]-r[a]); r[a] += d; free -= d
        rows.append(tuple(round(x, 6) for x in r))
    rows = list(dict.fromkeys(rows)); rng.shuffle(rows)
    return rows[:m]
def value(mass, edges, s, depth, rng, end, top=False, extra=()):
    if not mass: return 0, None
    r = static(mass, edges, s, target=T, tl=TL[s], seed=rng.random())
    if r[0] <= T+EPS or depth == 0 or time.time() > end: return r[0], 'static'
    best = r[0]; how = 'static'
    cands = list(extra)+requests(mass, r[1], s, rng, 8 if top else 4)
    for R in cands:
        w = 0; wf = None
        for f in replies(mass, R, rng, 14 if top else 7):
            m2, e2 = split(mass, edges, f)
            v = value(m2, e2, s-1, depth-1, rng, end)[0]
            if v > w: w, wf = v, f
            if w >= best-1e-6: break
            if time.time() > end: return best, how+' TIMEOUT'
        if top: print('   R', [round(x, 3) for x in R], 'worst', round(w, 4), [round(x, 3) for x in wf], flush=True)
        if w < best: best, how = w, R
        if best <= T+EPS: break
    return best, how
if __name__ == '__main__':
    d = int(sys.argv[1]); bud = float(sys.argv[2]); p = [float(Fr(x)) for x in sys.argv[3].split(',')]
    rng = random.Random(int(sys.argv[4]) if len(sys.argv) > 4 else 0)
    ex = [(1/3, 1/6, 1/6, 0, 0, 0), (2/9, 2/9, 2/9, 0, 0, 0)]
    ex = [tuple(min(a, b) for a, b in zip(e, triple(p))) for e in ex]
    print(sys.argv[3], value(triple(p), E6, 6, d, rng, time.time()+bud, True, ex))
