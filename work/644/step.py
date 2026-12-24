# Given a state (Venn cells of m edges, units 1/U of k), find requests R (|R|=2/3) that survive the confined adversary.
# usage: python step.py tag U m "cell:mass,..." budget tl [unit] ["R" ...]   cell = string of edge numbers, e.g. 13:6 ; R in same format
import sys, random, time
from cube import cube_lib, refine
T = 2/3
def parse(s, m):
    c = [0]*(1 << m)
    for q in s.split(','):
        a, b = q.split(':'); c[sum(1 << (int(i)-1) for i in a if i != '0')] = float(b)
    return c
def show(c): return {''.join(str(i+1) for i in range(8) if j >> i & 1) or '0': round(x, 3) for j, x in enumerate(c) if x > 1e-9}
def attack(L, cells, R, m, U, rng, bud, tl, nmax=10**9, first=()):
    """search reply + confined S beating the remaining rows; returns (value, F, S) of the first hit or worst"""
    full = (1 << m)-1; t0 = time.time(); worst = (0, None, None); seen = set(); n = 0
    act = [i for i in range(full+1) if cells[i] > 1e-9]
    live = [i for i in act if any(i | j == full for j in act)]
    while time.time()-t0 < bud and n < nmax:
        cap = [max(0, a-b) for a, b in zip(cells, R)]; e = U; F = [0]*len(cells); o = live[:]; rng.shuffle(o)
        for i in o:
            d = min(cap[i], e)
            if rng.random() < .25: d = d*rng.choice([.5, .25, .75])
            F[i] = d; e -= d
        for i in o: d = min(cap[i]-F[i], e); F[i] += d; e -= d
        c = refine(cells, F, 0)
        exc = sum(c)-5*U/3; o = [i for i in range(len(c)) if c[i] > 1e-9]; rng.shuffle(o)
        if exc > 0:
            for f in (rng.choice([1, 1, .5]), 1):
                for i in o: d = min(c[i], exc)*f; c[i] -= d; exc -= d
        k = tuple(round(x, 6) for x in c)
        if k in seen: n += .02; continue
        seen.add(k); n += 1; mm = [x/U for x in c]
        v = L.query(mm, T, tl)[0]
        if v > T+1e-6: v = L.query(mm, T, 5*tl)[0]
        if v > T+.002: v = L.query(mm, T, 3)[0]
        if v > worst[0]: worst = (v, F, c)
        if v > T+.002: break
    return worst+(int(n),)
def cand(cells, m, U, rng, unit):
    act = [i for i in range(len(cells)) if cells[i] > 1e-9 and any(i | j == len(cells)-1 for j in range(len(cells)) if cells[j] > 1e-9)]
    R = [0]*len(cells); e = 2*U/3
    for _ in range(200):
        i = rng.choice(act); d = min(unit, cells[i]-R[i], e); R[i] += d; e -= d
        if e < 1e-9: break
    return tuple(round(x, 6) for x in R)
if __name__ == '__main__':
    tag, U, m = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]); cells = parse(sys.argv[4], m)
    bud, tl, unit = float(sys.argv[5]), float(sys.argv[6]), float(sys.argv[7])
    L = cube_lib(m+1, tag=tag); rng = random.Random(len(tag)*7+ord(tag[0])); T0 = time.time()
    if len(sys.argv) > 8:
        for q in sys.argv[8:]:
            w = attack(L, cells, parse(q, m), m, U, rng, bud, tl); print(q, 'LOST' if w[0] > T+.002 else 'survives', w[3], round(w[0], 5), show(w[1]), show(w[2]), flush=True)
    else:
        S = {}; tried = 0; dead = set()
        while time.time()-T0 < bud:
            if len(S) >= 8 or (S and rng.random() < .5): R = min(S, key=lambda r: S[r])
            else:
                R = cand(cells, m, U, rng, unit)
                if R in dead or R in S: continue
                tried += 1
            w = attack(L, cells, R, m, U, rng, 4, tl, nmax=40)
            if w[0] > T+.002: S.pop(R, None); dead.add(R)
            else: S[R] = S.get(R, 0)+w[3]
        print('tried', tried, 'dead', len(dead), 'pats', len(L.pats), 'survivors:')
        for R in sorted(S, key=lambda r: -S[r])[:8]: print(S[R], show(R))
    L.save()
