# Round 10: one-reply request search with DERIVED-TRIPLE static tests: if G avoids Ei cap Ej, the triple (Ei,Ej,G) is heavy with profile
# (|EiEj|, |G Ei|, |G Ej|); if its six-row static value is <= t the state is won.     HEURISTIC (sampled states)
# usage: gen11.py t dl secs mode p,q,r ...    mode B (p = p0) or light (p>=q>=r, all <= dl, lexicographically least (p,q); other sizes <= dl or > dl)
import sys, time, random, itertools, pickle, glob
from gen10 import *
import fam10
TINY = Fr(1, 1000)
def pats6():
    out = []; seen = set()
    for f in sorted(glob.glob('map10_lib_*.pkl')):
        for x in pickle.load(open(f, 'rb')):
            if x not in seen: seen.add(x); out.append(x)
    return out
class E6v:
    def __init__(e, t):
        e.L = LB.Lib(6, LB.E6, 6, None); e.L.rng = random.Random(2); e.t = float(t); e.memo = {}
        for x in pats6(): e.L.key.add(x); e.L.pats.append(x)
        e.L.reset()
    def val(e, prof, tl=0.0):
        P = [max(0.0, float(x)) for x in prof]; k = tuple(round(x, 3) for x in P)
        if k in e.memo and (tl == 0 or e.memo[k][1] >= tl): return e.memo[k][0]
        p, q, r = P; v = e.L.query([r, q, p, max(0, 1-p-q), max(0, 1-p-r), max(0, 1-q-r)], e.t, tl or 1, search=tl > 0)[0]
        s = q+r; x = p
        for x, s in ((p, q+r), (q, p+r), (r, p+q)):
            t = e.t
            if x+s <= t and 2*x <= 3*t-1 and 3*s <= 3*t-1: v = min(v, t)
            if s <= t <= x+s and 2*x <= 3*t-1 and 4*x+3*s <= 7*t-2 and 2*x+3*s <= 4*t-1: v = min(v, t)
        e.memo[k] = (v, tl); return v
def cases11(t, dl, prof, req, mode):
    p, q, r = prof; P = sizes(p, q, r); p0 = p if mode == 'B' else dl
    d = min(dl, 2-t-2*p0); hi = [max(Fr(0), P[i]-req[i]) for i in range(6)]; out = []
    inter = [(1, 2, p, 2), (1, 3, q, 1), (2, 3, r, 0)]; av = [(i, j, sz) for i, j, sz, l in inter if hi[l] == 0]
    if mode == 'light': d = dl
    for ty in itertools.product('dc', repeat=3):
        c = [tuple([Fr(1)]+[Fr(-1)]*6)]
        for j in (1, 2, 3): c.append(tr(j, -1, d+TINY) if ty[j-1] == 'd' else tr(j, 1, -p0+TINY))
        dead = [(i, j, sz) for i, j, sz in av if sz <= dl and ty[i-1] == 'd' and ty[j-1] == 'd']
        if mode == 'B':
            if dead: continue
            subs = [[tr(1, 1, -q+TINY)], [tr(2, 1, -q+TINY)]] if hi[2] == 0 else [[]]
        else:   # light triple with least (p,q): new light triple (sz,Ti,Tj) must have max >= p, or (max,med) >= (p,q)
            subs = [[]]
            for i, j, sz in dead:
                if sz == p: opt = [[tr(i, 1, -q+TINY)], [tr(j, 1, -q+TINY)]]
                else: opt = [[tr(i, 1, -p+TINY)], [tr(j, 1, -p+TINY)]]
                subs = [a+b for a in subs for b in opt]
        for k, s in enumerate(subs):
            Q = from_ineqs([Fr(0)]*6, hi, c+s)
            if Q is not None: out.append((''.join(ty)+str(k), Q))
    return out, av
def test11(E, S6, t, dl, prof, req, mode, tl=0.4, rnd=20, rng=random, maxn=400):
    cs, av = cases11(t, dl, prof, req, mode); w = 0; info = None; n = 0; pts = []
    for lab, Q in cs:
        V = Q.V; pts.append((lab, cent(Q))); sv = V if len(V) <= 40 else rng.sample(V, 40); pts += [(lab, v) for v in sv]
        mx = [v for v in V if not any(x != v and all(a <= b for a, b in zip(v, x)) for x in V)]
        pts += [(lab, v) for v in mx if v not in sv]
        for _ in range(rnd):
            vs = rng.sample(V, min(len(V), rng.choice([2, 3, 4, 5]))); c = [rng.randint(1, 6) for _ in vs]; S = sum(c)
            pts.append((lab, tuple(sum(a*v[i] for a, v in zip(c, vs))/S for i in range(6))))
    rng.shuffle(pts); hard = []
    for lab, v in pts[:maxn]:
        n += 1; T = [None]+[float(ev(tr(j), v)) for j in (1, 2, 3)]
        ds = [S6.val((float(sz), T[i], T[j])) for i, j, sz in av]; x = min(ds+[9])
        if x <= E.t+1e-4: continue
        x = min(x, E.val(v, tl))
        if x > E.t+1e-4 and n > 8 and x < E.t+0.03:
            for _ in range(3):
                x = min(x, E.val(v, 1.2))
                if x <= E.t+1e-4: break
        if x > E.t+1e-4:
            for i, j, sz in av: x = min(x, S6.val((float(sz), T[i], T[j]), 0.3))
        if x > w: w = x; info = (lab, [round(float(a), 3) for a in v], [round(a, 3) for a in T[1:]])
        if x > E.t+1e-4: return x, info, n
    return w, info, n
def reqs11(t, prof, steps=5):
    """structured: avoid A subset of doubles fully (one or two), the rest of the budget split over the other atoms on a coarse grid"""
    P = sizes(*prof); out = []
    for A in ((0,), (1,), (2,), (0, 1), (0, 2), (1, 2)):
        left = t-sum(P[a] for a in A)
        if left < 0: continue
        oth = [i for i in range(6) if i not in A]
        for order in itertools.permutations(oth, 3):
            for f in (1, Fr(1, 2)):
                R = [Fr(0)]*6; l = left
                for a in A: R[a] = P[a]
                for n, i in enumerate(order):
                    x = min(l*(f if n == 0 else 1), P[i]); R[i] += x; l -= x
                if l <= Fr(1, 10**6): out.append(tuple(R))
    return list(dict.fromkeys(out))
def search11(t, dl, secs, mode, prof, seed=3, show=4, stop=1, S6=None):
    rng = random.Random(seed); E = Ev(prof, t); S6 = S6 or E6v(t); T0 = time.time()
    v0 = S6.val(prof, 2.0); L1 = named10(t, prof)+[x[3] for x in fam10.fam(t, prof, 3)]; L2 = reqs11(t, prof); rng.shuffle(L2); rng.shuffle(L1)
    L = [x for y in itertools.zip_longest(L1, L2) for x in y if x is not None]; res = []; k = 0; wins = 0
    while time.time()-T0 < secs:
        if L and (rng.random() < .75 or not res): req = L.pop(0)
        else:
            res.sort(key=lambda x: (x[0] > float(t)+1e-4, -x[1])); b = rng.choice(res[:5])[2]; P = sizes(*prof); req = list(b); i, j = rng.sample(range(6), 2)
            x = min(req[i], P[j]-req[j])*rng.choice([Fr(1), Fr(1, 2), Fr(1, 4)]); req[i] -= x; req[j] += x; req = tuple(req)
        if any(req == y[2] for y in res): continue
        k += 1; w, info, n = test11(E, S6, t, dl, prof, req, mode, 0.3, 15, rng); res.append((w, n, req, info))
        if w <= float(t)+1e-4: wins += 1
        if wins >= stop: break
    res.sort(key=lambda x: (x[0] > float(t)+1e-4, -x[1])); E.save()
    print('lib12', E.n0, len(E.good), end=' '); print('t', float(t), mode, [round(float(x), 4) for x in prof], 'static %.4f' % v0, 'tried', k, 'WINS' if wins else 'none', wins, round(time.time()-T0), 's')
    for x in res[:show if not wins else wins]: print('    %.4f n=%d' % x[:2], [round(float(y), 3) for y in x[2]], x[3], flush=True)
    return res
if __name__ == '__main__':
    t = F(sys.argv[1]); dl = F(sys.argv[2]); S6 = E6v(t)
    for a in sys.argv[5:]: search11(t, dl, float(sys.argv[3]), sys.argv[4], tuple(F(x) for x in a.split(',')), S6=S6)
