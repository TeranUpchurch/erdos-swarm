# Round 11: request search at a fixed profile (p = p0, q, r) of B / LL / LH / HH.  Score of a request = max over sampled replies of
# min(main 5-row board value [library LP, then CP-SAT], six-row value of the derived triples, t if K1+/K2+ wins a derived triple).  HEURISTIC.
# usage: python score11.py t dl secs cp p,q,r [p,q,r ...]
import sys, time, random, pickle, glob, os
from fractions import Fraction as Fr
from gen10 import *
from gen10 import cases10
import farm, r10b
TAG = os.getpid()
def tup(p): return tuple(sum(1 << S for S in ms) for ms in p)
def mklib(n, E, s, files):
    L = LB.Lib(n, E, s, None); L.rng = random.Random(1)
    for f in files:
        try:
            for x in pickle.load(open(f, 'rb')):
                if len(x) == n and x not in L.key: L.key.add(x); L.pats.append(x)
        except Exception: pass
    L.reset(); L.newD = []; return L
class Ev11:
    def __init__(e, t, dl):
        e.t = float(t); e.dl = dl; e.T = t; e.M = mklib(12, E12, 5, sorted(glob.glob('sc11_*.pkl'))+sorted(glob.glob('lib12_5_*.pkl'))[:6])
        e.S = mklib(6, LB.E6, 6, [])
        for p in (pickle.load(open('lib11_static.pkl', 'rb')) if os.path.exists('lib11_static.pkl') else [])+r10b.lib6():
            x = tup(p)
            if x not in e.S.key: e.S.key.add(x); e.S.pats.append(x)
        e.S.reset(); e.new = []; e.ncp = 0
    def K(e, x, s):
        t = e.t; z = 1e-6
        return (x+s <= t+z and 9*x+2*s <= 15*t-5+z and 3*x+2*s <= 6*t-2+z and 3*s <= 3*t-1+z) or \
               (s <= t+z and x+s >= t-z and 10*x+3*s <= 16*t-5+z and 4*x+3*s <= 7*t-2+z and 2*x+3*s <= 4*t-1+z)
    def triple(e, a):
        a = [max(0., x) for x in a]
        if any(e.K(a[i], sum(a)-a[i]) for i in range(3)): return e.t-0.03
        return e.S.query([a[0], a[1], a[2], max(0, 1-a[1]-a[2]), max(0, 1-a[0]-a[2]), max(0, 1-a[0]-a[1])], e.t-0.03, 0, search=False, maxlp=12)[0]
    def val(e, m, trs, cut, cp):
        v = min([e.triple(a) for a in trs]+[9])
        if v <= cut: return v
        v = min(v, e.M.query(m, cut, 0, search=False)[0])
        if v <= cut or cp <= 0: return v
        w, pat, lb = farm.cps(m, E12, list(range(6, 12)), 5, cp, N=400, workers=3); e.ncp += 1
        if pat is not None:
            fam = tup([list(p) if p else [31] for p in pat])
            if fam not in e.M.key: e.M.store(list(fam), np.ones(5)/5, None, 0); e.new.append(fam)
            v = min(v, w, e.M.query(m, cut, 0, search=False)[0])
        return v
    def save(e):
        f = 'sc11_%d.pkl' % TAG; pickle.dump(e.new, open(f, 'wb'))
import numpy as np
INT = [(1, 2, 2), (1, 3, 1), (2, 3, 0)]
def score(e, prof, req, cut, cp, rng, rnd=12, casef=cases10):
    P = sizes(*prof); M12 = mass12(P); av = [(i, j, l) for i, j, l in INT if req[l] >= P[l]]; w = 0; info = None; n = 0; pts = []
    for lab, Q in casef(e.T, e.dl, prof, req):
        mx = [v for v in Q.V if not any(x != v and all(a <= b for a, b in zip(v, x)) for x in Q.V)]; pts += [(lab, v) for v in mx]
        for _ in range(rnd):
            vs = rng.sample(mx, min(len(mx), rng.choice([2, 2, 3, 4]))); c = [rng.randint(1, 6) for _ in vs]; S = sum(c)
            pts.append((lab, tuple(sum(a*v[i] for a, v in zip(c, vs))/S for i in range(6))))
    rng.shuffle(pts)
    for lab, v in pts:
        n += 1; m = [max(0., float(ev(c, v))) for c in M12]; T = [0]+[float(ev(tr(j), v)) for j in (1, 2, 3)]
        x = e.val(m, [(float(P[l]), T[i], T[j]) for i, j, l in av], cut, cp)
        if x > w: w = x; info = (lab, [round(float(a), 3) for a in v])
        if x > cut: return w, info, n
    return w, info, n
def named11(t, prof):
    p, q, r = prof; P = sizes(p, q, r); out = {}
    def add_(nm, order):       # order = list of (atom, amount or None = all); the rest of the budget is dropped if the order ends
        R = [Fr(0)]*6; l = t
        for a, x in order:
            y = min(l, P[a]-R[a], P[a] if x is None else max(Fr(0), x)); R[a] += y; l -= y
        if l <= Fr(1, 10**6): out[nm] = tuple(R)
    A = {'P1': 0, 'P2': 1, 'P3': 2, 'Q1': 3, 'Q2': 4, 'Q3': 5}
    add_('D', [(1, None), (2, 1-p-q), (0, None), (5, None), (2, None)])
    add_('N', [(1, None), (3, None), (0, None), (5, None), (2, None)])
    add_('M', [(2, None), (3, None), (0, None), (4, None), (1, None)])
    for hub, (l, a, b, qa, qb) in {'12': (2, 1, 0, 3, 4), '13': (1, 2, 0, 3, 5), '23': (0, 2, 1, 4, 5)}.items():
        h = (t-P[l])/2
        for f in (Fr(1, 2), Fr(1, 3), Fr(2, 3)):
            u = (t-P[l])*f; add_('bal'+hub+'_%d' % (6*f), [(l, None), (a, u), (b, t-P[l]-u), (qa, None), (qb, None)])
            add_('pri'+hub+'_%d' % (6*f), [(l, None), (qa, u), (qb, t-P[l]-u), (a, None), (b, None)])
            add_('mix'+hub+'_%d' % (6*f), [(l, None), (a, u), (qb, t-P[l]-u), (b, None), (qa, None)])
            add_('xim'+hub+'_%d' % (6*f), [(l, None), (qa, u), (b, t-P[l]-u), (a, None), (qb, None)])
    add_('Z', [(0, None), (1, None), (2, None), (3, None), (4, None)])
    add_('Z12', [(0, None), (1, None), (2, None)]); add_('Z23', [(2, None), (1, None), (0, None)]); add_('Z13', [(0, None), (2, None), (1, None)])
    add_('third', [(0, t/3), (1, t/3), (2, t/3), (2, None)])
    return out
def search(e, prof, secs, cp, rng, show=3):
    T0 = time.time(); N = named11(e.T, prof); P = sizes(*prof); best = []; seen = set(); q = list(N.items()); k = 0; cut = 0.9
    while time.time()-T0 < secs:
        if q: nm, req = q.pop(0)
        else:
            nm, req = rng.choice(best[:4])[1:3]; req = list(req); nm = nm.split('*')[0]+'*'
            for _ in range(rng.choice([1, 1, 2])):
                i, j = rng.sample(range(6), 2); x = min(req[i], P[j]-req[j])*rng.choice([Fr(1), Fr(1, 2), Fr(1, 4), Fr(1, 8)]); req[i] -= x; req[j] += x
            req = tuple(req)
        if req in seen: continue
        seen.add(req); k += 1; cut = min(best[min(2, len(best)-1)][0], best[0][0]+0.01) if best else 0.75
        w, info, n = score(e, prof, req, max(cut, e.t), cp, rng); best.append((w, nm, req, info, n)); best.sort(key=lambda x: (x[0], -x[4]))
        if best[0][0] <= e.t: break
    e.save(); print(' profile', [round(float(x), 4) for x in prof], 'requests', k, 'cpsat', e.ncp, round(time.time()-T0), 's', 'WIN' if best[0][0] <= e.t+1e-6 else '', flush=True)
    for w, nm, req, info, n in best[:show]: print('    %.4f %s' % (w, nm), [round(float(x), 3) for x in req], info, n, flush=True)
    return best
if __name__ == '__main__':
    t = Fr(sys.argv[1]); e = Ev11(t, Fr(sys.argv[2])); print('t', float(t), 'libs', len(e.M.pats), len(e.S.pats), flush=True)
    for a in sys.argv[5:]: search(e, tuple(F(x) for x in a.split(',')), float(sys.argv[3]), float(sys.argv[4]), random.Random(1))
