# Pattern library for static covers: patterns (families per atom) with stored duals for fast screening.
import random, time, pickle, os
import numpy as np
from cov import lp, extend, comp, bits
E6 = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)]
E12 = []
for a, b in E6: E12 += [(a, b), (a, b+6), (b, a+6)]      # atoms a in F, a+6 not in F
def nbrs(n, E):
    nb = [[] for _ in range(n)]
    for a, b in E: nb[a].append(b); nb[b].append(a)
    return nb
class Lib:
    def __init__(L, n, edges, s, path=None):
        L.n, L.s, L.nb, L.path = n, s, nbrs(n, edges), path
        L.pats = []; L.duals = []; L.owner = []; L.key = set(); L.pc = np.array([[S >> j & 1 for j in range(s)] for S in range(1 << s)], float)
        L.D = np.zeros((0, n)); L.rng = random.Random(0); L.lps = 0
        if path and os.path.exists(path):
            with open(path, 'rb') as f:
                for p in pickle.load(f): L.pats.append(p); L.key.add(p)
            L.reset()
    def reset(L):
        # trivial duals: uniform row prices
        L.D = np.array([L.dualvec(p, np.ones(L.s)/L.s) for p in L.pats]).reshape(-1, L.n); L.owner = list(range(len(L.pats)))
    def dualvec(L, p, y):
        c = L.pc @ y
        return np.array([min(c[S] for S in bits(f)) for f in p])
    def save(L):
        with open(L.path, 'wb') as f: pickle.dump(L.pats, f)
    def solve(L, m, i):
        v, sup, d, sol = lp(list(m), L.pats[i], L.s); L.lps += 1
        y = np.maximum(0, np.array(d)); y /= max(1e-12, y.sum())
        L.newD.append(L.dualvec(L.pats[i], y)); L.owner.append(i)
        return v, sup, y, sol
    def flush(L):
        if L.newD: L.D = np.vstack([L.D]+[x[None] for x in L.newD]); L.newD = []
    def bounds(L, m):
        v = L.D @ m; b = np.full(len(L.pats), -1.0); np.maximum.at(b, np.array(L.owner), v); return b
    def query(L, m, target, tl=1.0, search=True, maxlp=60):
        """min over library, then local search. returns (value, pattern index or None, sol)"""
        m = np.array(m, float); L.newD = []; t0 = time.time(); best = 9; bi = None; bs = None; sup0 = None
        k = 0
        while L.pats and k < maxlp:
            b = L.bounds(m); i = int(np.argmin(b))
            if b[i] >= best-1e-7: break
            v, sup, y, sol = L.solve(m, i); L.flush(); k += 1
            if v < best: best, bi, bs, sup0, dy = v, i, sol, sup, y
            if best <= target+1e-7: return best, bi, bs
        if not search: return best, bi, bs
        C = comp(L.s); full = (1 << L.s)-1; rng = L.rng; cur = None; stall = 0
        while time.time()-t0 < tl:
            if cur is None or stall > 60:
                if sup0 is not None and rng.random() < .6: cur, cv, cy = [x | 1 << full for x in sup0], best, dy
                else:
                    cv = 9
                    for _ in range(12):
                        f2 = L.rstart(rng, full); r2 = L.add(f2, m)
                        if r2[0] < cv: cv, cur, cy, sl = r2; fam = f2
                    if cv < best-1e-7:
                        best, sup0, dy, bs = cv, cur, cy, sl
                        bi = L.store(fam, dy, bi, target)
                        if best <= target+1e-7: break
                stall = 0
            fam = list(cur)
            for _ in range(rng.choice([1, 1, 2, 3])):
                a = rng.randrange(L.n)
                if m[a] < 1e-9 and rng.random() < .8: continue
                c = L.pc @ cy; pr = min(c[S] for S in bits(fam[a]))
                cand = [S for S in range(1, full+1) if not fam[a] >> S & 1 and c[S] < pr-1e-7] or [rng.randrange(1, full+1)]
                S = rng.choice(cand); fam[a] |= 1 << S
                for b in L.nb[a]: fam[b] &= C[S]
            fam = extend([x | 1 << full for x in fam], L.nb, L.s, rng)
            v, sup, d, sol = lp(list(m), fam, L.s); L.lps += 1
            stall = 0 if v < cv-1e-7 else stall+1
            if v <= cv+(.004 if rng.random() < .15 else 1e-7):
                cv, cur, cy = v, [x | 1 << full for x in sup], np.maximum(0, np.array(d))
            if v < best-1e-7:
                best, sup0, dy, bs = v, sup, np.maximum(0, np.array(d)), sol
                bi = L.store(fam, dy, bi, target)
                if best <= target+1e-7: break
        return best, bi, bs
    def store(L, fam, dy, bi, target):
        p = tuple(fam)
        if p in L.key: return bi
        L.key.add(p); L.pats.append(p); bi = len(L.pats)-1
        L.newD = [L.dualvec(p, dy/max(1e-12, dy.sum()))]; L.owner.append(bi); L.flush()
        return bi
    def rstart(L, rng, full):
        fam = [1 << full]*L.n
        if rng.random() < .3: return extend(fam, L.nb, L.s, rng)
        C = comp(L.s)
        def allowed(a):
            A = C[full]
            for b in L.nb[a]:
                for T in bits(fam[b]): A &= C[T]
            return A
        order = list(range(L.n)); rng.shuffle(order)
        for a in order[:rng.choice([1, 1, 2, 3])]:   # seed with a random set partition of the rows, where allowed
            o = list(range(L.s)); rng.shuffle(o); k = rng.choice([1, 2, 2, 3, 3, 4]); A = allowed(a)
            for j in range(k):
                S = sum(1 << x for x in o[j::k])
                if S and A >> S & 1 and (a not in L.nb[a] or all(S & T for T in bits(fam[a]))): fam[a] |= 1 << S
        return extend(fam, L.nb, L.s, rng)
    def add(L, fam, m):
        v, sup, d, sol = lp(list(m), fam, L.s); L.lps += 1
        return v, [x | 1 << ((1 << L.s)-1) for x in sup], np.maximum(0, np.array(d)), sol
