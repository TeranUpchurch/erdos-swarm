# Round 8 engine: exact polytope splitting with fixed mask patterns ("facet splitting").
# A state z in Q^n (z may contain profile AND reply coordinates).  A "test" is a convex condition on z that wins the state:
#   * pattern test: masses m_a(z) affine, bad atom pairs E, s rows; a pattern = allowed masks per atom (cross-intersecting on E);
#     z passes if the masses can be split over the allowed masks with all row loads <= t (LP).  By LP duality this is
#     sum_a m_a(z) * min_{S in pat_a} lam(S) <= t for all lam in the simplex: violated lam's are the cuts we split on.
#   * linear test: a list of linear inequalities.
# A polytope whose vertices all pass one test is won.  Everything is in exact rationals; GLOP only proposes solutions.
import pickle, os, time, itertools
from fractions import Fraction as Fr
import numpy as np
from ortools.linear_solver import pywraplp
from ortools.sat.python import cp_model

STRICT = True     # round 9: place EVERY atom of positive mass (dropping atoms whose neighbours vanish at a vertex breaks convexity)
CUTSLACK = None   # round 9: set to Fr(0) to cut exactly along the LP-dual inequality (tight corners)
class Poly:
    """vertices (tuples of Fraction) and constraints c=(a0,a1..an): a0+a.z >= 0 ; inc[v] = frozenset of tight constraint ids"""
    __slots__ = ('V', 'C', 'inc', 'path')
    def __init__(s, V, C, inc=None):
        s.V = V; s.C = C; s.path = ()
        s.inc = inc if inc is not None else [frozenset(i for i, c in enumerate(C) if ev(c, v) == 0) for v in V]
def ev(c, v): return c[0]+sum((a*x for a, x in zip(c[1:], v) if a), Fr(0))
def box(lo, hi):
    n = len(lo); C = []
    for i in range(n):
        e = [Fr(0)]*(n+1); e[0] = -Fr(lo[i]); e[i+1] = Fr(1); C.append(tuple(e))
        e = [Fr(0)]*(n+1); e[0] = Fr(hi[i]); e[i+1] = Fr(-1); C.append(tuple(e))
    V = [tuple(Fr(x) for x in v) for v in itertools.product(*[(lo[i], hi[i]) if lo[i] != hi[i] else (lo[i],) for i in range(n)])]
    return Poly(V, C)
def cut(P, c):
    """P cap {c >= 0}, or None if empty / lower-dimensional sliver only touching (no strictly positive vertex)"""
    val = [ev(c, v) for v in P.V]
    if all(x >= 0 for x in val): return P
    pos = [i for i, x in enumerate(val) if x > 0]
    if not pos: return None
    neg = [i for i, x in enumerate(val) if x < 0]
    k = len(P.C); C = P.C+[c]
    V = [P.V[i] for i in range(len(val)) if val[i] >= 0]
    inc = [P.inc[i] | ({k} if val[i] == 0 else frozenset()) for i in range(len(val)) if val[i] >= 0]
    n = len(P.V[0])
    for i in pos:
        for j in neg:
            com = P.inc[i] & P.inc[j]
            if len(com) < min(n-1, 1) : continue
            if any(l != i and l != j and com <= P.inc[l] for l in range(len(P.V))): continue
            a, b = val[i], -val[j]
            V.append(tuple((x*b+y*a)/(a+b) for x, y in zip(P.V[i], P.V[j]))); inc.append(com | {k})
    # drop redundant constraints (tight nowhere) lazily: keep ids stable
    used = frozenset().union(*inc)
    if len(used) < len(C)-8:
        mp = {}; C2 = []
        for u in sorted(used): mp[u] = len(C2); C2.append(C[u])
        inc = [frozenset(mp[u] for u in s) for s in inc]; C = C2
    Q = Poly(V, C, inc); Q.path = P.path+(c,); return Q
def from_ineqs(lo, hi, cs):
    P = box(lo, hi)
    for c in cs:
        P = cut(P, tuple(Fr(x) for x in c))
        if P is None: return None
    P.path = (); return P
def neg(c): return tuple(-x for x in c)
def cent(P):
    m = len(P.V); return tuple(sum(v[i] for v in P.V)/m for i in range(len(P.V[0])))
def diam(P):
    A = np.array([[float(x) for x in v] for v in P.V]); return float((A.max(0)-A.min(0)).max())

def minimal(ms):
    ms = set(ms); return tuple(sorted(S for S in ms if not any(T != S and T & S == T for T in ms)))
def transv(sets, full):
    return minimal([S for S in range(1, full+1) if all(S & T for T in sets)])

class Board:
    """masses: list of affine forms (a0,a1..an) per atom; E bad pairs; s rows; t target; free = index lists of 'closing' atoms"""
    def __init__(b, mass, E, s, t, closers, lib):
        b.mass = [tuple(Fr(x) for x in m) for m in mass]; b.E = E; b.s = s; b.t = Fr(t); b.full = (1 << s)-1
        b.closers = closers   # atoms whose masks are recomputed as all minimal transversals of the masks of their neighbours
        b.nb = {a: [v if u == a else u for u, v in E if a in (u, v)] for a in range(len(mass))}
        b.libf = lib; b.lib = []; b.cuts = {}
        b.cache = {}
        if lib and os.path.exists(lib):
            for p in pickle.load(open(lib, 'rb')): b.add(p)
        b.nlp = 0
    def add(b, pat):
        pat = b.close(pat)
        if pat not in b.cuts: b.lib.insert(0, pat); b.cuts[pat] = []
        return pat
    def close(b, pat):
        pat = [tuple(p) for p in pat]
        for a in b.closers:
            if all(pat[v] or True for v in b.nb[a]):
                pat[a] = transv([T for v in b.nb[a] for T in pat[v]], b.full)
        return tuple(tuple(p) if p else (b.full,) for p in pat)
    def valid(b, pat): return all(S & T for u, v in b.E for S in pat[u] for T in pat[v])
    def m(b, z): return [ev(c, z) for c in b.mass]
    def lp(b, pat, z):
        """(True,None) or (False, lam or None)"""
        key = (pat, z)
        if key in b.cache: return b.cache[key]
        m = b.m(z)
        fm = [float(x) for x in m]
        for lam, co in b.cuts[pat]:
            if sum(c*x for c, x in zip(co, fm)) > float(b.t)+1e-9: return (False, lam)
        b.nlp += 1
        sv = pywraplp.Solver.CreateSolver('GLOP'); Z = sv.NumVar(0, 10, ''); X = {}; act = []
        for a in range(len(m)):
            if m[a] <= 0 or (not STRICT and all(m[v] <= 0 for v in b.nb[a])): continue
            if not pat[a]: b.cache[key] = (False, None); return b.cache[key]
            act.append(a)
            for S in pat[a]: X[a, S] = sv.NumVar(0, 10, '')
            sv.Add(sum(X[a, S] for S in pat[a]) == fm[a])
        rows = []
        for j in range(b.s):
            rows.append(sv.Add(sum(X[k] for k in X if k[1] >> j & 1)-Z <= 0))
        sv.Minimize(Z)
        if sv.Solve() != pywraplp.Solver.OPTIMAL: return (False, None)
        if Z.solution_value() <= float(b.t)-1e-9:
            load = [Fr(0)]*b.s; ok = True
            for a in act:
                vals = {S: Fr(X[a, S].solution_value()).limit_denominator(10**7) for S in pat[a]}
                vals = {S: x for S, x in vals.items() if x > 0}; tot = sum(vals.values())
                if tot == 0: tot = Fr(1); vals = {pat[a][0]: Fr(1)}
                for S, x in vals.items():
                    y = x*m[a]/tot
                    for j in range(b.s):
                        if S >> j & 1: load[j] += y
            if max(load) <= b.t: b.cache[key] = (True, None); return b.cache[key]
        lam = [max(0.0, -r.dual_value()) for r in rows]; T = sum(lam)
        if T < .5: return (False, None)
        raw = lam
        for D in (60, 2000, 10**6):
            lam = [Fr(x/T).limit_denominator(D) for x in raw]; T2 = sum(lam); lam = tuple(x/T2 for x in lam)
            ce = [min(sum(lam[j] for j in range(b.s) if S >> j & 1) for S in pat[a]) if pat[a] else Fr(0) for a in range(len(m))]
            if sum(c*x for c, x in zip(ce, m)) > b.t: break
        co = [float(c) for c in ce]
        b.cuts[pat].append((lam, co)); b.cache[key] = (False, lam); return b.cache[key]
    def cutform(b, pat, lam, c=None):
        """linear form >= 0 iff the lam-inequality holds: t - sum m_a c_a"""
        n = len(b.mass[0]); f = [Fr(0)]*n; f[0] = b.t-Fr(1, 4000)   # cut with a little slack: vertices on the cut then pass
        f[0] = b.t
        for a in range(len(b.mass)):
            if not pat[a]: continue
            ca = min(sum(lam[j] for j in range(b.s) if S >> j & 1) for S in pat[a])
            for i in range(n): f[i] -= ca*b.mass[a][i]
        d = Fr(1, 4000) if CUTSLACK is None else CUTSLACK
        if c is not None: d = min(d, max(Fr(0), ev(f, c)/2))
        f[0] -= d
        return tuple(f)
    def find(b, zs, tl=5.0, N=420, margin=0.0, workers=3):
        """CP-SAT: one pattern working at all states zs (loads <= t-margin)"""
        s = b.s; full = b.full; masks = range(1, full+1); M = cp_model.CpModel()
        ms = [[float(x) for x in b.m(z)] for z in zs]; A = len(b.mass)
        act = [a for a in range(A) if any(m[a] > 1e-9 for m in ms) and (STRICT or any(m[v] > 1e-9 for m in ms for v in b.nb[a]))]
        y = {(a, S): M.NewBoolVar('') for a in act for S in masks}
        for u, v in b.E:
            if u in act and v in act:
                for S in masks:
                    for T in masks:
                        if not S & T: M.AddBoolOr([y[u, S].Not(), y[v, T].Not()])
        cap = int((float(b.t)-margin)*N)
        L0 = None
        for m in ms:
            x = {}
            for a in act:
                w = int(round(m[a]*N))
                for S in masks: x[a, S] = M.NewIntVar(0, w, ''); M.Add(x[a, S] <= w*y[a, S])
                M.Add(sum(x[a, S] for S in masks) == w)
            Ls = [sum(x[a, S] for a in act for S in masks if S >> j & 1) for j in range(s)]
            for L in Ls: M.Add(L <= cap)
            if L0 is None:
                L0 = Ls
                for j in range(s-1): M.Add(Ls[j] >= Ls[j+1])
        sv = cp_model.CpSolver(); sv.parameters.max_time_in_seconds = tl; sv.parameters.num_workers = workers
        st = sv.Solve(M)
        if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE): return None, st == cp_model.INFEASIBLE
        pat = [tuple(S for S in masks if a in act and sv.Value(y[a, S])) for a in range(A)]
        # keep only used masks if y is loose: drop non-minimal ones
        pat = [minimal(p) for p in pat]
        return b.add(pat), False
    def save(b):
        if b.libf: pickle.dump(b.lib, open(b.libf, 'wb'))

class Lin:
    """linear test: all forms >= 0"""
    def __init__(s, name, forms): s.name = name; s.forms = [tuple(Fr(x) for x in f) for f in forms]
    def fail(s, z):
        w = None
        for f in s.forms:
            x = ev(f, z)
            if x < 0 and (w is None or x < w[0]): w = (x, f)
        return None if w is None else w[1]

def solve(P0, board, lins, mindiam=0.02, tl=5.0, maxtime=500, verbose=True, maxnodes=10**9, multi=True):
    """returns (leaves, left): leaves = list of (Poly, test)"""
    T0 = time.time(); stack = [(P0, None)]; leaves = []; left = []; nn = 0; last = T0; nf = 0
    while stack:
        P, pref = stack.pop(); nn += 1
        if time.time()-T0 > maxtime or nn > maxnodes: left.append(P); left += [q[0] for q in stack]; break
        if verbose and time.time()-last > 30:
            last = time.time(); print('  ..', nn, 'stack', len(stack), 'leaves', len(leaves), 'left', len(left), 'lib', len(board.lib) if board else 0, 'finds', nf, round(last-T0), flush=True)
        done = False; best = None
        if len(P.path) > 90: left.append(P); continue      # round 9 guard against endless thin cuts
        for L in lins:
            bad = [f for f in (L.fail(v) for v in P.V) if f is not None]
            if not bad: leaves.append((P, L.name)); done = True; break
            c = cent(P)
            if L.fail(c) is None:
                sc = len(bad)/len(P.V)
                if best is None or sc < best[0]: best = (sc, bad[0], L.name)
        if done: continue
        if board is None:
            if best is None: left.append(P); continue
            for f in (neg(best[1]), best[1]):
                Q = cut(P, f)
                if Q: stack.append((Q, None))
            continue
        c = cent(P); order = list(board.lib)
        if pref in order: order.remove(pref); order.insert(0, pref)
        for pat in order:
            ok = 0; fl = None; nf0 = 0
            cok, clam = board.lp(pat, c)
            if not cok: continue
            for v in P.V:
                o, lam = board.lp(pat, v)
                if o: ok += 1
                else:
                    nf0 += 1
                    if lam is not None: fl = (pat, lam)
                    if best is not None and nf0/len(P.V) >= best[0] and nf0 >= 1 and fl: break
            if ok == len(P.V):
                leaves.append((P, pat)); done = True
                board.lib.remove(pat); board.lib.insert(0, pat); break
            sc = nf0/len(P.V)
            if fl is not None and (best is None or sc < best[0]): best = (sc, board.cutform(*fl, c), pat)
        if done: continue
        if best is None or (best[0] > 0.25 and multi and nf < 10**9):
            # look for a pattern good for most of the cell
            pts = [c]
            if multi:
                far = sorted(P.V, key=lambda v: -sum(abs(float(a-b)) for a, b in zip(v, c)))[:4]
                pts += [tuple((a+3*b)/4 for a, b in zip(c, v)) for v in far]
            nf += 1; pat, inf = board.find(pts, tl=tl)
            if pat is None and best is None: pat, inf = board.find([c], tl=tl, margin=0.0005)
            if pat is not None: stack.append((P, pat)) if not (best and best[2] == pat) else None
            if pat is not None and not (best and best[2] == pat):
                multi_done = True
                # avoid endless loops: test directly
                stack.pop(); fails = [(v, board.lp(pat, v)) for v in P.V]; bad = [x for x in fails if not x[1][0]]
                if not bad: leaves.append((P, pat)); continue
                lam = next((x[1][1] for x in bad if x[1][1] is not None), None)
                if lam is not None and board.lp(pat, c)[0]:
                    sc = len(bad)/len(P.V)
                    if best is None or sc < best[0]: best = (sc, board.cutform(pat, lam, c), pat)
        if best is not None:
            f = best[1]; A = cut(P, f); B = cut(P, neg(f))
            if A is not None and B is not None and A is not P and B is not P:
                stack.append((B, None)); stack.append((A, best[2] if isinstance(best[2], tuple) else None)); continue
        if diam(P) <= mindiam: left.append(P); continue
        # bisect longest coordinate
        n = len(P.V[0]); rng = [(max(v[i] for v in P.V)-min(v[i] for v in P.V), i) for i in range(n)]; L, i = max(rng)
        mid = min(v[i] for v in P.V)+L/2; mid = mid.limit_denominator(2000) if L > Fr(1, 100) else mid
        f = [Fr(0)]*(n+1); f[0] = -mid; f[i+1] = Fr(1); f = tuple(f)
        for g in (f, neg(f)):
            Q = cut(P, g)
            if Q: stack.append((Q, None))
    if board: board.save()
    if verbose: print('  done nodes', nn, 'leaves', len(leaves), 'left', len(left), 'lib', len(board.lib) if board else 0, 'LPs', board.nlp if board else 0, 'finds', nf, round(time.time()-T0, 1), flush=True)
    return leaves, left
