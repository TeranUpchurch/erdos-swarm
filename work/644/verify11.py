# Round 11: INDEPENDENT checker for the certificate of f(k,9) <= t k + O(1) (trees cert11_<name>_<t>.pkl written by assemble11.py).
# usage: python verify11.py tnum tden name [name ...]      names: P_light P_B P_LL P_LH P_HH (profile trees), R_M1 R_N1 X_N2d ... (lemma trees)
# Imports nothing from the search code (only verify10.py for the roots of the lemmas M1, N1, N2, D, which it re-encodes independently).
# Every polytope is re-derived from its constraints: exact double description (rational vertices, adjacency by tight sets).
import sys, pickle, itertools, random, time
from fractions import Fraction as Fr
import numpy as np
from ortools.linear_solver import pywraplp
from scipy.optimize import linprog
t = Fr(int(sys.argv[1]), int(sys.argv[2])); DL = Fr(21, 50); names = sys.argv[3:]
sys.argv = ['verify10.py', str(t.numerator), str(t.denominator), '21', '50']
import verify10 as v10
F = lambda *a: tuple(Fr(x) for x in a)
def ev(c, z): return c[0]+sum((a*x for a, x in zip(c[1:], z) if a), Fr(0))
# ---------- polytopes: (vertices, constraints, tight sets as python ints)
class Pol:
    def __init__(s, V, C, T): s.V = V; s.C = C; s.T = T
def start(box):      # box = 2n constraints  -lo+z_i >= 0, hi-z_i >= 0
    n = len(box)//2; lo = [-box[2*i][0] for i in range(n)]; hi = [box[2*i+1][0] for i in range(n)]
    for i in range(n):
        assert [j for j in range(n) if box[2*i][1+j]] == [i] and box[2*i][1+i] == 1 and [j for j in range(n) if box[2*i+1][1+j]] == [i] and box[2*i+1][1+i] == -1 and lo[i] <= hi[i]
    V = sorted(set(itertools.product(*zip(lo, hi)))); return Pol(V, list(box), [sum(1 << j for j, c in enumerate(box) if ev(c, v) == 0) for v in V])
def meet(P, c):
    """P with c >= 0 added (None if empty)"""
    n = len(c)-1; val = [ev(c, v) for v in P.V]; bit = 1 << len(P.C); keep = [i for i, x in enumerate(val) if x >= 0]
    if not keep: return None
    V = [P.V[i] for i in keep]; T = [P.T[i] | (bit if val[i] == 0 else 0) for i in keep]; pos = [i for i, x in enumerate(val) if x > 0]; neg = [i for i, x in enumerate(val) if x < 0]
    if pos and neg:
        m = len(P.C); inc = np.array([[P.T[i] >> j & 1 for j in range(m)] for i in range(len(P.V))], np.float32)
        G = inc[pos] @ inc[neg].T
        for a, i in enumerate(pos):
            cand = [neg[b] for b in np.where(G[a] >= n-1.5)[0]]
            if not cand: continue
            com = inc[cand]*inc[i]; sup = ((com @ inc.T) >= com.sum(1)[:, None]-0.5).sum(1)       # vertices tight wherever both are tight
            for k, j in enumerate(cand):
                if sup[k] == 2:
                    x, y = val[i], -val[j]; V.append(tuple((u*y+w*x)/(x+y) for u, w in zip(P.V[i], P.V[j]))); T.append(P.T[i] & P.T[j] | bit)
    Q = Pol(V, P.C+[c], T); used = 0
    for x in T: used |= x
    if bin(used).count('1') < len(Q.C)-12:                       # drop constraints tight at no vertex
        ids = [j for j in range(len(Q.C)) if used >> j & 1]; Q.C = [Q.C[j] for j in ids]; Q.T = [sum(1 << a for a, j in enumerate(ids) if x >> j & 1) for x in T]
    return Q
def build(box, cs):
    P = start(box)
    for c in cs:
        P = meet(P, c)
        if P is None: return None
    return P
# ---------- patterns
MASKS = {}
def masks(f):
    if f not in MASKS: MASKS[f] = [S for S in range(1, 64) if f >> S & 1]
    return MASKS[f]
def pat_valid(pat, E, n, s):
    assert len(pat) == n; full = 1 << s
    for a in range(n): assert masks(pat[a]) and all(S < full for S in masks(pat[a])) and not pat[a] & 1
    for u, v in E:
        for S in masks(pat[u]):
            for T in masks(pat[v]): assert S & T, 'not cross-intersecting'
def load_ok(pat, m, s):
    """exact: every atom of positive mass is split over its masks with all s row loads <= t"""
    if any(x < 0 for x in m): return False
    act = [a for a in range(len(m)) if m[a] > 0]; sv = pywraplp.Solver.CreateSolver('GLOP'); Z = sv.NumVar(0, 10, ''); R = [sv.Constraint(-10, 0) for _ in range(s)]; X = {}
    for r in R: r.SetCoefficient(Z, -1)
    for a in act:
        c = sv.Constraint(float(m[a]), float(m[a]))
        for S in masks(pat[a]):
            x = X[a, S] = sv.NumVar(0, 10, ''); c.SetCoefficient(x, 1)
            for j in range(s):
                if S >> j & 1: R[j].SetCoefficient(x, 1)
    sv.Minimize(Z)
    if sv.Solve() != pywraplp.Solver.OPTIMAL: return False
    load = [Fr(0)]*s
    for a in act:
        w = {S: Fr(X[a, S].solution_value()).limit_denominator(10**9) for S in masks(pat[a])}; w = {S: x for S, x in w.items() if x > 0}; tot = sum(w.values())
        if not tot: return False
        for S, x in w.items():
            y = x*m[a]/tot
            for j in range(s):
                if S >> j & 1: load[j] += y
    return max(load) <= t
E6 = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)]                      # P1 P2 P3 Q1 Q2 Q3
# main board: atoms 0-2 = P_i n G, 3-5 = P_i \ G, 6-8 = Q_i n G, 9-11 = Q_i \ G; a pair of E6 is live iff one of its points lies in G
E12 = []
for u, v in E6:
    a, b = (u, u+3), ((v, v+3) if v < 3 else (v+3, v+6)); E12 += [(a[0], b[0]), (a[0], b[1]), (a[1], b[0])]
STAT = {'n': 0, 'main': 0, 'static': 0, 'lin': 0}
# ---------- linear profile tests, z = (p,q,r) = (|P3|,|P2|,|P1|)
def Kplus():
    T = {}
    for i, nm in enumerate('pqr'):
        g = lambda c0, cx, cs, i=i: tuple([Fr(c0)]+[Fr(cx) if j == i else Fr(cs) for j in range(3)])
        T['K1'+nm] = [g(t, -1, -1), g(15*t-5, -9, -2), g(6*t-2, -3, -2), g(3*t-1, 0, -3)]
        T['K2'+nm] = [g(-t, 1, 1), g(t, 0, -1), g(16*t-5, -10, -3), g(7*t-2, -4, -3), g(4*t-1, -2, -3)]
    return T
def lin_tests(piece):
    T = {k: (f, None) for k, f in Kplus().items()}
    T['M1'] = ([F(t-1, 0, 1, -1), F(t-1, 0, 1, 0)], 'R_M1L' if piece == 'light' else 'R_M1')          # light: lexicographic choice (Lemma A)
    if piece in ('B', 'LL', 'light'): T['N1'] = ([F(t-1, 1, 0, -1), F(-Fr(1, 20), 0, 1, 0)], 'R_N1L' if piece == 'light' else 'R_N1')
    if piece == 'B': T['N2d'] = ([F(-Fr(12, 25), 1, 0, 0), F(-Fr(1, 5), 0, 1, 0), F(1-t, -1, 0, 1), F(t-1+Fr(1, 25), 1, 0, -1)], 'X_N2d')
    return T
def walk(P, leaves, visit):
    """leaves = list of (path, test); path = tuple of cuts.  Children of a node must be complementary half-spaces."""
    if len(leaves) == 1 and not leaves[0][0]: visit(P, leaves[0][1]); return
    kids = {}
    for path, x in leaves: assert path, 'leaf above a leaf'; kids.setdefault(path[0], []).append((path[1:], x))
    fs = list(kids); assert len(fs) in (1, 2)
    if len(fs) == 2: assert tuple(-x for x in fs[0]) == tuple(fs[1]), 'children not complementary'
    else: assert all(ev(fs[0], v) >= 0 for v in P.V), 'missing sibling'
    for f in fs:
        Q = meet(P, f)
        if Q is not None: walk(Q, kids[f], visit)
def reply_tree(cell, A, leaves, lin, used):
    """A[i] = affine form (c0,cp,cq,cr) = the amount of P_{i+1} that G avoids"""
    m3 = [F(0, 0, 0, 1), F(0, 0, 1, 0), F(0, 1, 0, 0)]; A = [tuple(Fr(x) for x in f) for f in A]
    assert tuple(sum(f[i] for f in A) for i in range(4)) == (t, 0, 0, 0), 'request size'
    for v in cell.V:
        assert all(0 <= ev(A[i], v) <= ev(m3[i], v) for i in range(3)), 'request does not fit'; assert sum(v) <= 2-t, 'G cannot be completed inside the union'
    act = [i for i in range(3) if A[i] != m3[i]]; n = 3+len(act)+2; ix = {i: 4+k for k, i in enumerate(act)}
    def e(j, c=1): x = [Fr(0)]*(n+1); x[j] = Fr(c); return x
    def comb(*L): return tuple(sum(Fr(c)*f[i] for c, f in L) for i in range(n+1))
    one = e(0); up = lambda f: tuple(f)+(Fr(0),)*(n-3); zero = tuple([Fr(0)]*(n+1))
    u = [tuple(e(ix[i])) if i in ix else zero for i in range(3)]; P = [up(f) for f in m3]; p, q, r = P[2], P[1], P[0]
    Q = [comb((1, one), (-1, p), (-1, q)), comb((1, one), (-1, p), (-1, r)), comb((1, one), (-1, q), (-1, r))]
    g = [tuple(e(n-1)), tuple(e(n))]; g.append(comb((1, one), *[(-1, x) for x in u], (-1, g[0]), (-1, g[1])))      # |G| = 1
    box = []
    for i in range(3): lo = min(v[i] for v in cell.V); hi = max(v[i] for v in cell.V); a = e(i+1); a[0] = -lo; b = e(i+1, -1); b[0] = hi; box += [tuple(a), tuple(b)]
    for j in range(4, n+1): b = e(j, -1); b[0] = Fr(1); box += [tuple(e(j)), tuple(b)]
    cs = [up(c) for c in cell.C]+Q+[g[2]]+[comb((1, P[i]), (-1, up(A[i])), (-1, u[i])) for i in range(3)]+[comb((1, Q[i]), (-1, g[i])) for i in range(3)]
    R = build(box, cs); assert R is not None
    atoms = u+[comb((1, P[i]), (-1, u[i])) for i in range(3)]+g+[comb((1, Q[i]), (-1, g[i])) for i in range(3)]; stat = P+Q; okp = set()
    def visit(X, test):
        STAT['n'] += len(X.V)
        if isinstance(test, str):
            fs, rep = lin[test]; assert all(ev(f, v[:3]) >= 0 for f in fs for v in X.V); STAT['lin'] += 1
            if rep: used.setdefault(test, rep)
            return
        b, pat = test; E, at, s = ((E12, atoms, 5), (E6, stat, 6))[b]; STAT[('main', 'static')[b]] += 1
        if (b, pat) not in okp: pat_valid(pat, E, len(at), s); okp.add((b, pat))
        for v in X.V: assert load_ok(pat, [ev(a, v) for a in at], s), ('pattern fails', [float(x) for x in v])
    walk(R, leaves, visit)
def check_profile(nm):
    D = pickle.load(open('cert11_%s_%d_%d.pkl' % (nm, t.numerator, t.denominator), 'rb')); assert D['t'] == t; piece = nm[2:]
    root = v10.prof_root(piece); lin = lin_tests(piece); used = {}; k = {'S': 0, 'lin': 0, 'reply': 0}; T0 = time.time(); R = build(root[:6], root[6:])
    def visit(X, test):
        STAT['n'] += len(X.V)
        if isinstance(test, str):
            fs, rep = lin[test]; assert all(ev(f, v) >= 0 for f in fs for v in X.V); k['lin'] += 1
            if rep: used.setdefault(test, rep)
        elif test[0] == 'S':
            pat_valid(test[1], E6, 6, 6); k['S'] += 1
            for p, q, r in X.V: assert load_ok(test[1], [r, q, p, 1-p-q, 1-p-r, 1-q-r], 6)
        else: assert test[0] == 'reply'; k['reply'] += 1; reply_tree(X, test[1], test[2], lin, used)
    walk(R, D['leaves'], visit)
    for test, rep in used.items():      # {piece and test conditions} lies inside the profile constraints of the lemma's root
        cell = build(root[:6], root[6:]+list(lin[test][0]))
        if cell is None: continue
        rn = rep[2:] if rep.startswith('R_') else rep; n, cs, _, _, pos = v10.rep_root(rn); inv = {st: pr for pr, st in enumerate(pos) if st is not None}
        for c in cs:
            if any(c[1+i] != 0 for i in range(n) if i not in inv): continue
            f = [c[0], Fr(0), Fr(0), Fr(0)]
            for st, pr in inv.items(): f[1+pr] += c[1+st]
            assert all(ev(f, v) >= 0 for v in cell.V), ('profile outside the root of', rep, c)
    print(nm, 'OK', k, 'needs', sorted(set(used.values())), STAT, round(time.time()-T0), 's', flush=True)
def check_lemma(nm):
    D = pickle.load(open('cert11_%s_%d_%d.pkl' % (nm, t.numerator, t.denominator), 'rb')); assert D['t'] == t; T0 = time.time()
    n, cs, boards, der, pos = v10.rep_root(nm[2:] if nm.startswith('R_') else nm); R = build(cs[:2*n], cs[2*n:]); K = Kplus(); cnt = [0, 0]
    def visit(X, test):
        cnt[0] += 1; cnt[1] += len(X.V)
        if isinstance(test, str):       # K1+/K2+ of the derived triple, one index for the whole leaf
            assert der is not None; assert any(all(ev(f, der(v)) >= 0 for f in K[test[:2]+x] for v in X.V) for x in 'pqr'), 'K test fails'; return
        b, pat = test; E, mf, s = boards[b]; pat_valid(pat, E, len(mf(X.V[0])) if mf else 6, s)
        for v in X.V: assert load_ok(pat, mf(v) if mf else v10.mass6(*der(v)), s), ('pattern fails', [float(x) for x in v])
    walk(R, D['leaves'], visit); print(nm, 'OK', cnt[0], 'leaves', cnt[1], 'vertices', round(time.time()-T0), 's', flush=True)
def dd_test(N=12, seed=1):
    """the double description against linear programming: max of random directions over random cut sequences"""
    rng = random.Random(seed); bad = 0
    for _ in range(N):
        n = rng.choice([3, 5, 7, 8]); box = []
        for i in range(n): a = [Fr(0)]*(n+1); a[i+1] = Fr(1); b = [Fr(0)]*(n+1); b[0] = Fr(1); b[i+1] = Fr(-1); box += [tuple(a), tuple(b)]
        P = start(box); cs = []
        for _ in range(8):
            x = [Fr(rng.randint(1, 9), 10) for _ in range(n)]; c = [Fr(rng.choice([-2, -1, 0, 0, 1, 2])) for _ in range(n)]; f = tuple([-sum(a*b for a, b in zip(c, x))+Fr(1, 7)]+c); Q = meet(P, f)
            if Q is not None and any(c): P = Q; cs.append(f)
        A = [[-float(x) for x in c[1:]] for c in cs]; b = [float(c[0]) for c in cs]
        for v in P.V: assert all(ev(c, v) >= 0 for c in box+cs)
        for _ in range(20):
            d = [rng.gauss(0, 1) for _ in range(n)]; r = linprog([-x for x in d], A_ub=A or None, b_ub=b or None, bounds=[(0, 1)]*n, method='highs'); m = max(sum(a*float(x) for a, x in zip(d, v)) for v in P.V); assert abs(-r.fun-m) < 1e-7, 'DD vertex missing'
    print('double description test OK', N)
if __name__ == '__main__':
    dd_test()
    for nm in names: (check_profile if nm.startswith('P_') else check_lemma)(nm)
    print('CHECKED at t =', t, names)
