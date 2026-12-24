# Round 10: one-reply request search at a fixed profile with threshold dl (distant <= min(dl,2-t-2p), close >= p).
# usage: python gen10.py t dl secs p,q,r ...       HEURISTIC: vertices + random points of maximal faces
import sys, time, random, itertools
from fractions import Fraction as Fr
import gen9
from gen9 import *
import lib as LB
def cases10(t, dl, prof, req, extremal=True):
    p, q, r = prof; P = sizes(p, q, r); d = min(dl, 2-t-2*p); eps = Fr(1, 1000)
    hi = [max(Fr(0), P[i]-req[i]) for i in range(6)]; out = []
    inter = {(1, 2): (p, 2), (1, 3): (q, 1), (2, 3): (r, 0)}
    for ty in itertools.product('dc', repeat=3):
        c = [tuple([Fr(1)]+[Fr(-1)]*6)]
        for j in (1, 2, 3): c.append(tr(j, -1, d+eps) if ty[j-1] == 'd' else tr(j, 1, -p+eps))
        if any(hi[l] == 0 and sz <= dl and ty[i-1] == 'd' and ty[j-1] == 'd' for (i, j), (sz, l) in inter.items()): continue
        subs = [[]]
        if extremal and hi[2] == 0: subs = [[tr(1, 1, -q+eps)], [tr(2, 1, -q+eps)]]
        for k, s in enumerate(subs):
            Q = from_ineqs([Fr(0)]*6, hi, c+s)
            if Q is not None: out.append((''.join(ty)+str(k), Q))
    return out
class Ev:
    def __init__(e, prof, t, s=5):
        import glob, os, pickle
        e.L = LB.Lib(12, E12, s, None); e.L.rng = random.Random(time.time_ns() % 10**6); e.m = mass12(sizes(*prof)); e.t = float(t); e.new = 'lib12_%d_%d.pkl' % (s, os.getpid())
        for f in glob.glob('lib12_%d_*.pkl' % s):
            try:
                for x in pickle.load(open(f, 'rb')):
                    if x not in e.L.key: e.L.key.add(x); e.L.pats.append(x)
            except Exception: pass
        e.L.reset(); e.n0 = len(e.L.pats); e.good = set(); e.L.newD = []
    def val(e, z, tl):
        v, bi, _ = e.L.query([max(0.0, float(ev(c, z))) for c in e.m], e.t, tl)
        if v <= e.t+1e-3 and bi is not None: e.good.add(bi)
        return v
    def save(e):
        import pickle, os
        old = pickle.load(open(e.new, 'rb')) if os.path.exists(e.new) else []
        pickle.dump(list(dict.fromkeys(old+[e.L.pats[i] for i in sorted(e.good) if i >= e.n0])), open(e.new, 'wb'))
def test(E, t, dl, prof, req, tl=0.5, rnd=15, rng=random, worst=False):
    w = 0; info = None; n = 0; cs = cases10(t, dl, prof, req)
    for lab, Q in cs:
        mx = [v for v in Q.V if not any(x != v and all(a <= b for a, b in zip(v, x)) for x in Q.V)]
        pts = [cent(Q)]+mx
        for _ in range(rnd):
            vs = rng.sample(mx, min(len(mx), rng.choice([2, 2, 3, 4]))); c = [rng.randint(1, 6) for _ in vs]; S = sum(c)
            pts.append(tuple(sum(a*v[i] for a, v in zip(c, vs))/S for i in range(6)))
        for v in pts:
            n += 1; x = E.val(v, tl)
            if x > w: w = x; info = (lab, [round(float(a), 3) for a in v])
            if x > E.t+1e-4 and not worst: return x, info, n
    return w, info, n
def named10(t, prof):
    out = list(named(t, *prof)); p, q, r = prof; P = sizes(*prof)
    return [x for x in dict.fromkeys(out)]
if __name__ == '__main__':
    t = F(sys.argv[1]); dl = F(sys.argv[2]); secs = float(sys.argv[3])
    for a in sys.argv[4:]:
        prof = tuple(F(x) for x in a.split(',')); print('t', float(t), 'profile', a, flush=True); rng = random.Random(5)
        E = Ev(prof, t); T0 = time.time(); seeds = named10(t, prof); res = []; k = 0
        while time.time()-T0 < secs:
            if seeds: req = seeds.pop(0)
            elif res and rng.random() < .6:      # mutate good requests
                res.sort(key=lambda x: -x[1]); b = rng.choice(res[:4])[2]; P = sizes(*prof); req = list(b); i, j = rng.sample(range(6), 2)
                x = min(req[i], P[j]-req[j])*rng.choice([Fr(1), Fr(1, 2), Fr(1, 4)]); req[i] -= x; req[j] += x; req = tuple(req)
            else: req = requests(t, prof, rng)
            k += 1; v, info, n = test(E, t, dl, prof, req, 0.4, 12, rng)
            res.append((v, n, req))
            if v <= E.t+1e-4: print('  WIN', [round(float(x), 4) for x in req], 'v %.4f' % v, 'n', n, 'req#', k, round(time.time()-T0), flush=True); break
        else:
            res.sort(key=lambda x: -x[1])
            print('  none in', k, [(round(v, 4), n, [round(float(x), 3) for x in q]) for v, n, q in res[:3]], flush=True)
