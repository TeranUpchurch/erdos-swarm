# Better static evaluation: start from maximal extensions H of the r=9 witness (all assignments of known edges to H-rows),
# then local search started from the best of them.   Also one-step greedy adaptive evaluation using rows of static plans.
# usage: python seeded.py static D a,b,c/... secs        |  python seeded.py adapt D a,b,c/... secs
import sys, time, random, itertools
import numpy as np
from g9 import lp, tables, init, reply, vertices, POP
from randadv import maximal

R = 9; T0 = 2/3
W = ['1234', '035', '256', '0467', '028', '368', '1578']
LIB = []
def build(k=3, sd=0):
    LIB.clear()
    for j in range(k): LIB.append(maximal(R, [sum(1 << int(c) for c in w) for w in W], random.Random(sd+j)))
build()

def clean(atoms):
    d = {}
    for M, x in atoms:
        if x > 1e-9: d[M] = d.get(M, 0)+x
    at = sorted(d.items())
    return [a for a in at if any(a[0] & b[0] == 0 for b in at)]

def section(H, perm, at, i):
    """perm: H-row of each game row. returns bool n x 2^s"""
    s = R-i; key = np.zeros(1 << s, int)
    for j in range(s): key |= ((np.arange(1 << s) >> j) & 1) << perm[i+j]
    out = []
    for M, _ in at:
        b = sum(1 << perm[j] for j in range(i) if M >> j & 1); out.append(H[key | b])
    return np.array(out, dtype=bool)

def seeds(at, i, keep=6, cap=400, plans=None):
    m = np.array([a[1] for a in at]); s = R-i; res = []
    if plans is None:
        plans = []
        for hi in range(len(LIB)):
            for kn in itertools.permutations(range(R), i): plans.append((hi, kn+tuple(z for z in range(R) if z not in kn)))
        if len(plans) > cap: plans = random.sample(plans, cap)
    for hi, pm in plans:
        A = section(LIB[hi], pm, at, i)
        if not A.any(1).all() : continue
        r = lp(m, A, s)
        if r: res.append((r[0], (hi, pm), A, r))
    res.sort(key=lambda z: z[0]); return res[:keep]

def improve(at, i, start, T, target=-1., stall=30):
    """local search from allowed-matrix A with LP result r"""
    s = R-i; N, inc, up, dn = tables(s); full = N-1; ps = inc.sum(0); n = len(at)
    m = np.array([a[1] for a in at]); nb = [[w for w in range(n) if at[v][0] & at[w][0] == 0] for v in range(n)]
    t0 = time.time(); A, cur = start; glob = (cur, A)
    al = [int(sum(1 << int(S) for S in np.nonzero(A[v])[0])) for v in range(n)]; st = 0
    while st < stall and glob[0][0] > target+1e-9 and time.time()-t0 < T:
        st += 1; y = cur[1]; price = y @ inc
        cost = np.where(A, price, 9.).min(1); gain = np.where(A, 0., np.maximum(0, cost[:, None]-price))*m[:, None]; gain[:, 0] = 0
        if gain.max() < 1e-9: break
        e = int((gain*np.random.random(gain.shape)).argmax()); v0, S0 = e//N, e % N
        a2 = list(al); d = dn[full ^ S0]
        for w in nb[v0]: a2[w] &= ~d
        a2[v0] |= up[S0]
        k2 = (price*(1+.3*np.random.random((n, N)))+.1*np.random.random((n, N))+ps*.02+np.where(A, -.15, 0)).reshape(-1)
        for e in np.argsort(k2).tolist():
            v = e >> s; S = e & full
            if a2[v] >> S & 1: continue
            c = full ^ S
            for w in nb[v]:
                if a2[w] >> c & 1 or (w == v and S == 0): break
            else: a2[v] |= up[S]
        A2 = np.array([[a >> S & 1 for S in range(N)] for a in a2], dtype=bool); r = lp(m, A2, s)
        if r is None: continue
        if r[0] <= cur[0]+1e-9:
            if r[0] < cur[0]-1e-7: st = 0
            al, A, cur = a2, A2, r
            if r[0] < glob[0][0]-1e-9: glob = (r, A2)
    return glob

def static(atoms, i, T=2., target=-1., plans=None, keep=3, cap=400):
    at = clean(atoms)
    if not at: return 0., at, [], []
    sd = seeds(at, i, keep, cap, plans); t0 = time.time(); best = None; sols = []
    if not sd:                                   # no plan fits: random maximal structure through g9.stat
        from g9 import stat
        L, a2, use = stat(at, R-i, T, target, want=True); return L, a2, use, [(L, use, a2)]
    for L, pl, A, r in sd:
        g, _ = improve(at, i, (A, r), T/len(sd), target); sols.append((g[0], g[2], at))
        if best is None or g[0] < best[0]: best = (g[0], at, g[2])
        if g[0] <= target+1e-9: break
    sols.sort(key=lambda z: z[0]); return best[0], best[1], best[2], sols

def jobs(a):
    mode, D, p, T = a; random.seed(1); np.random.seed(1); st = init([x/D for x in p])
    if mode == 'static':
        L, at, use, _ = static(st, 3, T, keep=8, cap=1600); return p, L, [(at[v][0], [i+3 for i in range(6) if S >> i & 1], round(float(x)*D, 2)) for v, S, x in sorted(use)]
    return (p,)+adapt(clean(st), 3, T)

def rows_of(sol, i):
    """named vector per atom for each row of a static plan, ordered"""
    L, use, at = sol; out = []
    for j in range(R-i):
        x = [0.]*len(at)
        for v, S, val in use:
            if S >> j & 1: x[v] += float(val)
        out.append(x)
    return out

def topup(x, at, t):
    """scale request to total exactly t"""
    tot = sum(x)
    if tot >= t: return [z*t/tot for z in x]
    rem = [a[1]-z for a, z in zip(at, x)]; R0 = sum(rem); f = min(1., (t-tot)/R0) if R0 > 0 else 0
    return [z+f*q for z, q in zip(x, rem)]

def adapt(at, i, T, t=T0):
    """min over candidate rows of max over vertex extras of static value"""
    t0 = time.time(); n = 0
    L0, _, _, sols = static(at, i, T*.25, keep=8, cap=1600)
    cands = [topup(x, at, t) for s in sols[:5] for x in rows_of(s, i)]; tot = sum(a[1] for a in at); best = (9., None, None)
    seen = set()
    for x in cands:
        k = tuple(round(z, 4) for z in x)
        if k in seen or time.time()-t0 > T: continue
        seen.add(k); E = max(0., tot-1-t); w = (0., None); n += 1
        for e in vertices([a[1]-z for a, z in zip(at, x)], E):
            v = static(reply(at, [p+q for p, q in zip(x, e)], i), i+1, .4, target=t, cap=250)[0]
            if v > w[0]: w = (v, e)
            if v >= best[0]-1e-9: break
        if w[0] < best[0]: best = (w[0], [round(z, 4) for z in x], None if w[1] is None else [round(z, 4) for z in w[1]])
        if best[0] <= t+1e-9: break
    return L0, best, n

if __name__ == '__main__':
    from concurrent.futures import ProcessPoolExecutor
    D = int(sys.argv[2]); T = float(sys.argv[4])
    if sys.argv[3] == 'all':
        pts = [(a, b, c) for a in range(D+1) for b in range(a+1) for c in range(b+1) if a+b <= D]
    else: pts = [tuple(map(float, q.split(','))) for q in sys.argv[3].split('/')]
    with ProcessPoolExecutor(2) as ex:
        for r in ex.map(jobs, [(sys.argv[1], D, p, T) for p in pts]):
            print('p*%d' % D, r[0], 'n %.4f' % (3-sum(r[0])/D), 'static %.5f' % r[1], 'OK' if r[1] <= T0+1e-7 else 'BAD', *(r[2:] if len(sys.argv) > 5 else []), flush=True)
