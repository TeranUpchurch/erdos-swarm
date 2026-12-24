# Heuristic full game search. State = Venn cells (dict cellmask->mass, units: k=12, t=8) of m edges; s = 9-m rows left.
# solve(state): static win, or a request surviving a confined attack whose dangerous replies are solved recursively.
# usage: python play.py tag m state budget [verbose_depth]
import sys, random, time, json
from lib import Lib
T = 2/3; U = 12.0
LIBS = {}
STATS = {'static': 0}
def graph(c, m):
    full = (1 << m)-1; ks = sorted(k for k in c if c[k] > 1e-7)
    nb = {k: frozenset(j for j in ks if j | k == full) for k in ks}
    gr = {}
    for k in ks:
        if nb[k]: gr.setdefault(nb[k], []).append(k)
    gl = sorted(gr.values()); rep = {k: i for i, g in enumerate(gl) for k in g}
    es = tuple(sorted({tuple(sorted((rep[k], rep[j]))) for k in rep for j in nb[k]}))
    return [sum(c[k] for k in g) for g in gl], es, gl
def sval(c, m, s, tl):
    ms, es, gl = graph(c, m); STATS['static'] += 1
    if not ms: return 0.0
    # quick bound: total and area for loops skipped
    key = (len(ms), es, s)
    if key not in LIBS:
        L = LIBS[key] = Lib(len(ms), es, s); L.newD = []
    v = LIBS[key].query([x/U for x in ms], T, tl)[0]
    return v
def reply(c, R, m, rng, live):
    e = U; F = {}; o = live[:]; rng.shuffle(o)
    for i in o:
        cap = max(0, c[i]-R.get(i, 0)); d = min(cap, e)
        if rng.random() < .25: d *= rng.choice([.5, .5, .25, .75])
        F[i] = d; e -= d
    for i in o:
        d = min(max(0, c[i]-R.get(i, 0))-F[i], e); F[i] += d; e -= d
    bit = 1 << m; n = {}
    for k in c:
        f = F.get(k, 0)
        if f > 1e-9: n[k | bit] = f
        if c[k]-f > 1e-9: n[k] = c[k]-f
    if e > 1e-9: n[bit] = n.get(bit, 0)+e
    return n
def confine(c, rng):
    exc = sum(c.values())-5*U/3; c = dict(c); o = list(c); rng.shuffle(o)
    if exc > 0:
        for f in (rng.choice([1, 1, .5]), 1):
            for i in o: d = min(c[i], exc)*f; c[i] -= d; exc -= d
    return {k: v for k, v in c.items() if v > 1e-9}
def livecells(c, m):
    full = (1 << m)-1; return [i for i in c if any(i | j == full for j in c)]
def attack(c, R, m, rng, n, end):
    live = livecells(c, m); s = 9-m-1
    for _ in range(n):
        if time.time() > end: break
        d = confine(reply(c, R, m, rng, live), rng)
        v = sval(d, m+1, s, .15)
        if v > T+.002: v = sval(d, m+1, s, 1.2)
        if v > T+.002: return v, d
    return None
def cands(c, m, rng, unit):
    live = livecells(c, m); R = {}; e = 2*U/3
    for _ in range(300):
        i = rng.choice(live); d = min(unit, c[i]-R.get(i, 0), e)
        if d > 0: R[i] = R.get(i, 0)+d; e -= d
        if e < 1e-9: break
    return R
def nm(k): return ''.join(str(i+1) for i in range(9) if k >> i & 1) or '0'
def show(c): return '{'+' '.join('%s:%g' % (nm(k), round(c[k], 2)) for k in sorted(c, key=lambda q: nm(q)) if c[k] > 1e-9)+'}'
MEMO = {}
def solve(c, m, rng, end, depth=0, vd=3, tries=40):
    """returns 'W' , 'L' (no surviving request found) or '?' (time)"""
    s = 9-m; key = (m, tuple(sorted((k, round(v, 4)) for k, v in c.items())))
    if key in MEMO: return MEMO[key]
    v = sval(c, m, s, 1.0)
    if v <= T+1e-6: return 'W'
    pad = '  '*depth
    if depth <= vd: print(pad+'STATE', show(c), 'static', round(v, 4), 's', s, flush=True)
    if s <= 1: MEMO[key] = 'L'; return 'L'
    dead = 0; seen = set()
    for it in range(tries):
        if time.time() > end: return '?'
        R = cands(c, m, rng, 4 if it < 12 else rng.choice([4, 2, 2, 1])); rk = tuple(sorted(R.items()))
        if rk in seen: continue
        seen.add(rk); live = livecells(c, m)
        if attack(c, R, m, rng, 60, end): dead += 1; continue
        if attack(c, R, m, rng, 250, end): dead += 1; continue
        if time.time() > end: return '?'
        # dangerous replies
        D = {}
        for _ in range(60):
            d = reply(c, R, m, rng, live); kk = tuple(sorted((k, round(x, 4)) for k, x in d.items()))
            if kk in D: continue
            w = sval(d, m+1, s-1, .15)
            D[kk] = (w, d)
            if time.time() > end: return '?'
        L = sorted((x for x in D.values() if x[0] > T+1e-6), key=lambda x: -x[0])
        L = [x for x in L if sval(x[1], m+1, s-1, 1.0) > T+1e-6][:6] if len(L) else L
        if depth <= vd: print(pad+' try R', show(R), 'dead so far', dead, 'dangerous', len(L), flush=True)
        ok = True
        for w, d in L:
            r = solve(d, m+1, rng, end, depth+1, vd, max(12, tries//2))
            if r == '?': return '?'
            if r == 'L': ok = False; break
        if ok:
            if depth <= vd: print(pad+' WIN with', show(R), flush=True)
            MEMO[key] = 'W'; return 'W'
    if depth <= vd: print(pad+' NO request found; dead', dead, 'of', len(seen), flush=True)
    MEMO[key] = 'L'; return 'L'
if __name__ == '__main__':
    tag, m = sys.argv[1], int(sys.argv[2]); c = {}
    for q in sys.argv[3].split(','):
        a, b = q.split(':'); c[sum(1 << (int(i)-1) for i in a if i != '0')] = float(b)
    rng = random.Random(tag); end = time.time()+float(sys.argv[4])
    print(solve(c, m, rng, end, 0, int(sys.argv[5]) if len(sys.argv) > 5 else 2), STATS, 'libs', len(LIBS), sum(len(x.pats) for x in LIBS.values()))
