# Round 11 certifier: exact polytopes (rational vertices, vectorised adjacency), float LPs with stored duals, CP-SAT at uncovered vertices.
# A cell is won if ONE test holds at all its vertices.  Leaves are re-checked exactly by verify11.py.
import time, random, pickle, os, sys, glob
from fractions import Fraction as Fr
import numpy as np
from ortools.linear_solver import pywraplp
from cov import extend, bits
from lib import nbrs
from eng8 import minimal
from win11 import cpd
EPS = 2e-7
def rnd(f, D=5000):
    m = max(abs(x) for x in f[1:]); return tuple((Fr(x)/m).limit_denominator(D) for x in f)
class Cell:
    __slots__ = ('V', 'C', 'I', 'path', 'F')
    def __init__(s, V, C, I, path=()): s.V = V; s.C = C; s.I = I; s.path = path; s.F = np.array([[1.0]+[float(x) for x in v] for v in V])
def ev(c, v): return c[0]+sum((a*x for a, x in zip(c[1:], v) if a), Fr(0))
def boxcell(lo, hi):
    import itertools
    n = len(lo); C = []
    for i in range(n):
        e = [Fr(0)]*(n+1); e[0] = -Fr(lo[i]); e[i+1] = Fr(1); C.append(tuple(e)); e = [Fr(0)]*(n+1); e[0] = Fr(hi[i]); e[i+1] = Fr(-1); C.append(tuple(e))
    V = [tuple(Fr(x) for x in v) for v in itertools.product(*zip(lo, hi))]
    return Cell(V, C, np.array([[ev(c, v) == 0 for c in C] for v in V], bool))
def cut(P, c):
    n = len(P.V[0]); val = [ev(c, v) for v in P.V]; sg = np.array([(x > 0)-(x < 0) for x in val]); pos = np.where(sg > 0)[0]; ng = np.where(sg < 0)[0]
    if len(ng) == 0: return P
    if len(pos) == 0: return None
    I = P.I.astype(np.float32); cnt = I[pos] @ I[ng].T; a, b = np.where(cnt >= n-1-0.5); V = []; J = []
    keep = np.where(sg >= 0)[0]; V = [P.V[i] for i in keep]; J = [np.append(P.I[i], sg[i] == 0) for i in keep]
    for s in range(0, len(a), 2000):
        ia, ib = pos[a[s:s+2000]], ng[b[s:s+2000]]; com = P.I[ia] & P.I[ib]; k = com.sum(1); num = ((com.astype(np.float32) @ I.T) >= k[:, None]-0.5).sum(1)
        for i, j, cm, q in zip(ia, ib, com, num):
            if q == 2:
                x, y = val[i], -val[j]; V.append(tuple((u*y+w*x)/(x+y) for u, w in zip(P.V[i], P.V[j]))); J.append(np.append(cm, True))
    J = np.array(J); C = P.C+[c]; use = J.any(0)
    # keep only constraints tight somewhere
    C = [C[i] for i in np.where(use)[0]]; J = J[:, use]
    return Cell(V, C, J, P.path+(c,))
def fromineqs(lo, hi, cs):
    P = boxcell(lo, hi)
    for c in cs:
        P = cut(P, tuple(Fr(x) for x in c))
        if P is None: return None
    P.path = (); return P
def cent(P): m = len(P.V); return tuple((sum(v[i] for v in P.V)/m).limit_denominator(10**6) for i in range(len(P.V[0])))
class Bd:
    """forms: affine mass per atom; hub atoms first in CP; s rows"""
    def __init__(b, forms, E, hub, s, t, pats=(), name=''):
        b.f = np.array([[float(x) for x in f] for f in forms]); b.forms = forms; b.n = len(forms); b.E = E; b.hub = list(hub); b.s = s; b.t = float(t); b.name = name
        b.nb = nbrs(b.n, E); b.pc = np.array([[S >> j & 1 for j in range(s)] for S in range(1 << s)], float); b.pats = []; b.key = {}; b.D = np.zeros((0, b.n)); b.own = np.zeros(0, int); b.ok = {}; b.rng = random.Random(3); b.used = {}; b.nlp = 0
        for p in pats: b.add(p)
    def add(b, fam):
        fam = tuple(fam)
        if fam in b.key: return b.key[fam]
        i = len(b.pats); b.pats.append(fam); b.key[fam] = i; b.D = np.vstack([b.D, b.dv(i, np.ones(b.s)/b.s)]); b.own = np.append(b.own, i); return i
    def dv(b, i, y): c = b.pc @ y; return np.array([[min(c[S] for S in bits(f)) for f in b.pats[i]]])
    def lp(b, i, m, vk):
        k = (i, vk)
        if k in b.ok: return True
        b.nlp += 1; sv = pywraplp.Solver.CreateSolver('GLOP'); Z = sv.NumVar(0, 10, ''); rows = [sv.Constraint(-10, 0) for _ in range(b.s)]
        for r in rows: r.SetCoefficient(Z, -1)
        for a in range(b.n):
            if m[a] <= 1e-12: continue
            c = sv.Constraint(m[a], m[a])
            for S in bits(b.pats[i][a]):
                x = sv.NumVar(0, 10, ''); c.SetCoefficient(x, 1)
                for j in range(b.s):
                    if S >> j & 1: rows[j].SetCoefficient(x, 1)
        sv.Minimize(Z); st = sv.Solve()
        if st == pywraplp.Solver.OPTIMAL and Z.solution_value() <= b.t-EPS: b.ok[k] = 1; return True
        y = np.maximum(0, np.array([-r.dual_value() for r in rows])); y = y/max(1e-12, y.sum()); b.D = np.vstack([b.D, b.dv(i, y)]); b.own = np.append(b.own, i); return False
    def viol(b, M):      # patterns x vertices: known violations
        X = (b.D @ M.T) > b.t-EPS/2; out = np.zeros((len(b.pats), len(M)), bool); np.logical_or.at(out, b.own, X); return out
    def find(b, m, tl):
        w, pat = cpd(m, b.E, b.hub, b.n, b.s, tl, b.t-0.0005, N=600, floor=0.01)
        if w is None: return None, pat
        full = (1 << b.s)-1; comp_ = None; ids = []
        fam0 = [sum(1 << S for S in p) if p else 1 << full for p in pat]
        for _ in range(4): ids.append(b.add(extend([x | 1 << full for x in fam0], b.nb, b.s, b.rng)))
        return ids[0], None
def solve(P0, B, lins, maxtime, tl=4, stoplost=6, mindiam=0.003, log=True, maxfind=400):
    T0 = time.time(); stack = [P0]; leaves = []; left = []; lost = []; nf = 0; nn = 0; last = T0; tried = set()
    L = [(nm, np.array([[float(x) for x in f] for f in fs]), fs) for nm, fs in lins]
    while stack:
        P = stack.pop(); nn += 1
        if time.time()-T0 > maxtime or len(lost) >= stoplost: left += [P]+stack; break
        if log and time.time()-last > 20: last = time.time(); print('   ..', nn, 'stack', len(stack), 'leaves', len(leaves), 'lib', [len(b.pats) for b in B], 'finds', nf, 'nv', len(P.V), 'lps', sum(b.nlp for b in B), round(last-T0), flush=True)
        done = False; c = P.F.mean(0); nv = len(P.V); cov = np.zeros(nv, bool); best = None
        for nm, A, fs in L:
            X = P.F @ A.T; bad = (X < -1e-12).any(1); cov |= ~bad
            if not bad.any(): leaves.append((P, nm)); done = True; break
            if (A @ c >= 0).all():
                i = int(np.argmin(X.min(0))); q = (bad.sum()/nv, tuple(fs[i]))
                if best is None or q[0] < best[0]: best = q
        if done: continue
        Ms = [np.maximum(0, P.F @ b.f.T) for b in B]; cs = [np.maximum(0, b.f @ c) for b in B]
        while not done:
            bb = best
            for bi, b in enumerate(B):
                if not b.pats: continue
                M = Ms[bi]; W = b.viol(M); cnt = W.sum(1); cb = b.viol(cs[bi][None])[:, 0]; it = 0
                while True:
                    it += 1; sc = cnt+1000*cb*(cnt > 0); i = int(np.argmin(sc))
                    if sc[i] >= 1000 or it > 400: i = None; break
                    if cnt[i] > 0 and not b.lp(i, cs[bi], 'c%d' % id(P)): cb = b.viol(cs[bi][None])[:, 0]; continue
                    ok = True; un = np.where(~W[i])[0]
                    if cnt[i] == 0:
                        for v in un[np.argsort(-(b.D[b.own == i] @ M[un].T).max(0))]:
                            if not b.lp(i, M[v], P.V[v]): ok = False; break
                        if ok: leaves.append((P, (bi, b.pats[i]))); b.used[i] = b.used.get(i, 0)+1; done = True; break
                    else:      # verify a few unviolated vertices so the count is honest
                        for v in un[np.argsort(-(b.D[b.own == i] @ M[un].T).max(0))][:12]:
                            if not b.lp(i, M[v], P.V[v]): ok = False; break
                        if ok:
                            break
                    X = b.D[-1:] @ M.T > b.t-EPS/2; W[i] |= X[0]; cnt[i] = W[i].sum()
                if done: break
                if i is not None and (bb is None or cnt[i]/nv < bb[0]):
                    ds = np.where(b.own == i)[0]; vio = ((b.D[ds] @ M.T) > b.t-EPS/2).sum(1); d = b.D[ds[int(np.argmax(vio))]]
                    f = -(d @ b.f); f[0] += b.t; g = f/np.abs(f[1:]).max(); sl = max(0.0, min(0.0003, float(g @ c)/2)); g[0] -= sl
                    bb = (cnt[i]/nv, tuple(Fr(float(x)).limit_denominator(5000) for x in g))
                cov |= ~W.all(0)
            if done: break
            un = [i for i in range(nv) if not cov[i] and P.V[i] not in tried]
            if un and nf < maxfind and time.time()-T0 < maxtime:
                i = max(un, key=lambda i: np.abs(P.F[i]-c).sum()); tried.add(P.V[i]); got = False
                for bi, b in enumerate(B):
                    if bi and not b.pats: continue
                    k, pr = b.find([float(x) for x in Ms[bi][i]], tl if bi == 0 else tl/2); nf += 1
                    if k is not None: got = True; cov[i] = True; break
                    if bi == 0: pr0 = pr
                if not got:
                    lost.append((P.V[i], pr0))
                    if log: print('   LOST', [round(float(x), 4) for x in P.V[i]], 'proved' if pr0 else 'timeout', round(time.time()-T0), flush=True)
                continue
            break
        if done: continue
        ext = P.F.max(0)-P.F.min(0)
        if ext.max() <= mindiam: left.append(P); continue
        A = B_ = None
        if bb is not None: A = cut(P, bb[1]); B_ = cut(P, tuple(-x for x in bb[1]))
        if A is None or B_ is None or A is P or B_ is P or len(P.path) > 60:
            j = int(np.argmax(ext)); mid = Fr(float(P.F[:, j].min()+ext[j]/2)).limit_denominator(2000); f = [Fr(0)]*len(P.F[0]); f[0] = -mid; f[j] = Fr(1); A = cut(P, tuple(f)); B_ = cut(P, tuple(-x for x in f))
        stack += [Q for Q in (B_, A) if Q is not None and Q is not P]
    if log: print('  nodes', nn, 'leaves', len(leaves), 'left', len(left), 'lost', len(lost), 'finds', nf, 'lib', [len(b.pats) for b in B], 'lps', sum(b.nlp for b in B), round(time.time()-T0, 1), 's', flush=True)
    return leaves, left, lost
