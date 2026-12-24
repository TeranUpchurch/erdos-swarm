# Round 9: generic one-reply evaluator at a FIXED profile (p,q,r).  z = (u1,u2,u3,v1,v2,v3): masses of G in P1,P2,P3,Q1,Q2,Q3.
# request = amounts avoided (a1,a2,a3,c1,c2,c3), sum <= t.  Gap rule, light triples, extremality, K1/K2 for the new triples are used.
# HEURISTIC filter: vertices + centre of every type-case polytope; then (optional) full solve() at the fixed profile.
QX = None
import itertools, random, time, sys
from fractions import Fraction as Fr
from eng8 import *
E12 = [(0, 1), (0, 2), (1, 2)]+[(i, 3+j) for i in range(3) for j in range(3) if i != j]+[(i, 6+i) for i in range(3)]+[(i, 9+i) for i in range(3)]+[(3+i, 6+i) for i in range(3)]
def F(x): return Fr(x).limit_denominator(10000)
def sizes(p, q, r): return [r, q, p, 1-p-q, 1-p-r, 1-q-r]
def mass12(P):
    e = lambda i, s, c: tuple([c]+[Fr(s) if j == i else Fr(0) for j in range(6)])
    return [e(i, 1, Fr(0)) for i in range(3)]+[e(i, -1, P[i]) for i in range(3)]+[e(3+i, 1, Fr(0)) for i in range(3)]+[e(3+i, -1, P[3+i]) for i in range(3)]
TR = {1: (1, 2, 3), 2: (0, 2, 4), 3: (0, 1, 5)}   # trace of G on E_j as index triples
def tr(j, s=1, c=0): return tuple([Fr(c)]+[Fr(s) if i in TR[j] else Fr(0) for i in range(6)])
def add(f, g, a=1, b=1): return tuple(a*x+b*y for x, y in zip(f, g))
def cases(t, p, q, r, req, extremal=True):
    """list of (label, Poly, lins)"""
    P = sizes(p, q, r); lam = (2-t)/3; d = min(t/2, 2-t-2*p) if p >= lam else t/2
    # below lam the Step 2 bound 2-t-2p is weaker than t/2 or equal, so min() is still right
    d = min(t/2, 2-t-2*p)
    hi = [max(Fr(0), P[i]-req[i]) for i in range(6)]
    out = []
    inter = {(1, 2): (p, 2), (1, 3): (q, 1), (2, 3): (r, 0)}
    for ty in itertools.product('dc', repeat=3):
        c = [tuple([Fr(1)]+[Fr(-1)]*6)]
        for j in (1, 2, 3): c.append(tr(j, -1, d+Fr(1, 1000)) if ty[j-1] == 'd' else tr(j, 1, -p))
        bad = False; lins = []
        for (i, j), (sz, l) in inter.items():
            if hi[l] > 0: continue
            if sz <= t/2 and ty[i-1] == 'd' and ty[j-1] == 'd': bad = True
            # new triple E_i,E_j,G with profile (sz, T_i, T_j): K1 / K2 with each index
            Ts = [tuple([sz]+[Fr(0)]*6), tr(i), tr(j)]; one = tuple([Fr(1)]+[Fr(0)]*6)
            for x in range(3):
                X = Ts[x]; S = add(Ts[(x+1) % 3], Ts[(x+2) % 3]); f = lambda c0, cx, cs: add(tuple([Fr(c0)]+[Fr(0)]*6), add(X, S, cx, cs))
                lins.append(Lin('K1', [f(t, -1, -1), f(3*t-1, -2, 0), f(3*t-1, 0, -3)]))
                lins.append(Lin('K2', [f(-t, 1, 1), f(t, 0, -1), f(3*t-1, -2, 0), f(7*t-2, -4, -3), f(4*t-1, -2, -3)]))
        if bad: continue
        subs = [[]]
        if extremal and hi[2] == 0: subs = [[tr(1, 1, -(QX or q)+Fr(1, 1000))], [tr(2, 1, -(QX or q)+Fr(1, 1000))]]
        for k, s in enumerate(subs):
            Q = from_ineqs([Fr(0)]*6, hi, c+s)
            if Q is not None: out.append((''.join(ty)+str(k), Q, lins))
    return out
def evalreq(t, prof, req, bd, tl=1.0, extremal=True, full=False, verbose=False, maxv=60):
    """returns (ok, info).  bd = Board on mass12 of this profile"""
    cs = cases(t, *prof, req, extremal); nv = 0
    for lab, Q, lins in cs:
        pts = sorted(Q.V, key=lambda v: -sum(v))
        # maximal vertices only (value is monotone in the masses)
        mx = [v for v in pts if not any(w != v and all(a <= b for a, b in zip(v, w)) for w in pts)]
        for v in [cent(Q)]+mx[:maxv]:
            nv += 1
            if any(L.fail(v) is None for L in lins): continue
            if any(bd.lp(pt, v)[0] for pt in list(bd.lib)): continue
            pt, inf = bd.find([v], tl=tl, workers=2)
            if pt is None or not bd.lp(pt, v)[0]: return False, (lab, [round(float(x), 3) for x in v], nv)
    if full:
        for lab, Q, lins in cs:
            lv, lf = solve(Q, bd, lins, mindiam=0.01, tl=tl, maxtime=25, verbose=verbose)
            if lf: return None, (lab, [round(float(x), 3) for x in cent(lf[0])], len(lf))
    return True, (len(cs), nv)
def requests(t, prof, rng):
    """structured random requests: fill atoms fully in random order; the first partially with prob."""
    P = sizes(*prof); req = [Fr(0)]*6; left = t
    order = list(range(6)); w = [rng.random()*(1.6 if i < 3 else 1.0) for i in range(6)]; order.sort(key=lambda i: -w[i])
    for i in order:
        f = rng.choice([1, 1, 1, Fr(1, 2), Fr(1, 3), Fr(2, 3), 0]); x = min(left, F(P[i]*f)); req[i] = x; left -= x
    for i in order:
        x = min(left, P[i]-req[i]); req[i] += x; left -= x
    return tuple(req)
def search(t, prof, secs, seed=0, seeds=(), tl=0.8, lib=None, extremal=True, verbose=True, full=True):
    rng = random.Random(seed); T0 = time.time(); bd = Board(mass12(sizes(*prof)), E12, 5, t, list(range(6, 12)), lib)
    n = 0; seen = set(); best = []
    q = list(seeds)
    while time.time()-T0 < secs:
        req = q.pop(0) if q else requests(t, prof, rng)
        if req in seen: continue
        seen.add(req); n += 1
        ok, info = evalreq(t, prof, req, bd, tl, extremal, full)
        if ok or ok is None:
            if verbose: print('  WIN' if ok else '  vertices ok, cells left', [round(float(x), 4) for x in req], info, 'n', n, round(time.time()-T0), flush=True)
            best.append((ok, req))
            if ok: break
        elif verbose and info[2] > 25: print('    lost', [round(float(x), 3) for x in req], info, flush=True)
    bd.save()
    if verbose: print('  tried', n, 'lib', len(bd.lib), flush=True)
    return best
def named(t, p, q, r):
    P = sizes(p, q, r); out = []
    def mk(d):
        v = [F(d.get(i, 0)) for i in range(6)]
        if all(0 <= v[i] <= P[i] for i in range(6)) and sum(v) <= t+Fr(1, 10**6): out.append(tuple(v))
    k = q+t-1
    # M / N type (S in R, S in Q)
    for A, B, a, b, hubQ, R, QE in [(2, 1, p, q, 3, 0, 4), (1, 2, q, p, 3, 0, 5), (2, 0, p, r, 4, 1, 3), (0, 2, r, p, 4, 1, 5), (1, 0, q, r, 5, 2, 3), (0, 1, r, q, 5, 2, 4)]:
        s = b+t-1
        if s < 0: continue
        for x in (min(s, P[R]), s/2, max(Fr(0), s-P[QE])):
            mk({A: a, hubQ: 1-a-b, R: x, QE: s-x})
    if QX:
        s = QX+t-1
        for x in (min(s, r), s/2, Fr(0)): mk({2: p, 3: 1-p-q, 1: q-QX, 0: x, 4: s-x})
        s = t+p-1            # T1 < p
        for x in (min(s, r), s/2, Fr(0)): mk({2: p, 3: 1-p-q, 1: q-p, 0: x, 4: s-x})
    # K2 type
    for X, Y, Z in ((0, 1, 2), (1, 0, 2), (2, 0, 1)): mk({Y: P[Y], Z: P[Z], X: min(P[X], t-P[Y]-P[Z])})
    return out
if __name__ == '__main__':
    t = F(sys.argv[1]); secs = float(sys.argv[2])
    for a in sys.argv[3:]:
        prof = tuple(F(x) for x in a.split(',')); QX = prof[3] if len(prof) > 3 else None; prof = prof[:3]; print('t', float(t), 'profile', a, flush=True)
        search(t, prof, secs, seeds=named(t, *prof), lib=None)
