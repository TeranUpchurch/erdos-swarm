# Adaptive recursion on the confined game (exploratory upper bound on the player's need, up to the search quality).
# V(state,i,d) = static(state,i) if d=0 else min over candidate requests of max over vertex-extras of V(next,i+1,d-1).
# usage: python board2.py start t depth ncand
#   start = 'disj' (E1,E2 disjoint) or 'p:a,b,c' (triple, i=3)
import sys, time, random
import numpy as np
import seeded
from seeded import static, clean, rows_of, topup
from g9 import reply, vertices, init

def V(at, i, d, t, nc, budget):
    at = clean(at)
    if not at: return 0., None
    L, _, _, sols = static(at, i, budget, target=t, keep=4, cap=300)
    if d == 0 or L <= t+1e-9: return L, None
    cands = []
    for s in sols[:3]:
        for x in rows_of(s, i): cands.append(topup(x, at, t))
    random.shuffle(cands); cands = cands[:nc]
    tot = sum(a[1] for a in at); E = max(0., tot-1-t); best = (L, None)
    for x in cands:
        w = 0.; arg = None
        for e in vertices([a[1]-z for a, z in zip(at, x)], E):
            v, _ = V(reply(at, [p+q for p, q in zip(x, e)], i), i+1, d-1, t, nc, budget)
            if v > w: w, arg = v, e
            if w >= best[0]-1e-9: break
        if w < best[0]: best = (w, ([round(z, 3) for z in x], arg and [round(z, 3) for z in arg]))
        if best[0] <= t+1e-9: break
    return best

def job(a):
    start, t, d, nc, sd = a; random.seed(sd); np.random.seed(sd)
    if start == 'disj': at, i = [(2, 1.), (1, 1.)], 2
    else: at, i = init([float(eval(z)) for z in start[2:].split(',')]), 3
    t0 = time.time(); v = V(at, i, d, t, nc, .3)
    return start, t, d, v, time.time()-t0

if __name__ == '__main__':
    from concurrent.futures import ProcessPoolExecutor
    starts = sys.argv[1].split('/'); ts = [float(eval(z)) for z in sys.argv[2].split(',')]; d = int(sys.argv[3]); nc = int(sys.argv[4])
    with ProcessPoolExecutor(2) as ex:
        for r in ex.map(job, [(s, t, d, nc, 1) for s in starts for t in ts]):
            print(r[0], 't %.4f' % r[1], 'depth', r[2], 'value %.4f' % r[3][0], 'WIN' if r[3][0] <= r[1]+1e-7 else '', r[3][1], 'sec %.0f' % r[4], flush=True)
