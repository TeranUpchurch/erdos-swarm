# Round 9 STRICT copy of verify8.py (every atom of positive mass placed). Round 8: INDEPENDENT checker of the cert8_*.pkl certificate trees (t = 71/100).
# It re-encodes every root region and every linear test from the mathematics (not imported from the search code),
# re-enumerates the vertices of every leaf by brute force over all n-subsets of its constraints (exact rationals),
# checks that the leaves of each tree cover its root (every split is a complementary pair f >= 0, -f >= 0), and checks each
# leaf test at every vertex in exact arithmetic (mask patterns: explicit split of each atom over its masks, exact loads).
import pickle, itertools, sys
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
t = Fr(71, 100); lam = (2-t)/3; b = 1-2*t/3; h = lambda p: 1-t/2-p/2; ETA = Fr(1, 1000); dl = Fr(1, 50)
assert lam == Fr(43, 100)
def F(*a): return tuple(Fr(x) for x in a)
def box(lo, hi):
    n = len(lo); out = []
    for i in range(n):
        e = [Fr(0)]*(n+1); e[0] = -Fr(lo[i]); e[i+1] = Fr(1); out.append(tuple(e))
        e = [Fr(0)]*(n+1); e[0] = Fr(hi[i]); e[i+1] = Fr(-1); out.append(tuple(e))
    return out
# ---------- root regions; constraint (a0,a1..an) means a0 + a.z >= 0
def prof_root(name):     # z = (p,q,r)
    if name == 'B':   # p0 in [lam,b]; q,r <= min(t/2, 2-t-2p); r <= q
        return box([lam, 0, 0], [b, t/2, t/2])+[F(2-t, -2, -1, 0), F(0, 0, 1, -1)]
    if name == 'LL':  # p0 in [t/2,lam]; r <= q <= t/2
        return box([t/2, 0, 0], [lam, t/2, t/2])+[F(0, 0, 1, -1)]
    if name == 'LH':  # p0 in [t/2,lam]; p <= q <= h(p); r <= t/2
        return box([t/2, 0, 0], [lam, 1, t/2])+[F(0, -1, 1, 0), F(1-t/2, -Fr(1, 2), -1, 0)]
    if name == 'HH':  # p <= r <= q <= h(p)
        return box([t/2, 0, 0], [lam, 1, 1])+[F(0, -1, 0, 1), F(0, 0, 1, -1), F(1-t/2, -Fr(1, 2), -1, 0)]
def rep_root(case, plo, phi, smax):   # z = (x,s,w,g,h)
    c = box([plo, 0, 0, 0, 0], [phi, smax, 1, 1, 1])
    c += [F(-t, 1, 1, 0, 0, 0),        # x+s >= t   (request fits: t-s points of the big P)
          F(-t, 1, 1, -1, 0, 0),       # w <= x+s-t
          F(0, -1, 0, 0, 1, 0),        # g >= x     (forced trace, gap rule / extremality)
          F(1, 0, -1, 0, -1, 0),       # g <= |Q| = 1-s
          F(1, 0, 0, -1, -1, -1),      # w+g+h <= 1 = |G|
          F(2, -2, -1, 0, 0, -1),      # h <= |Q_a|+|Q_b| = 2-2x-s
          F(1-dl, -1, -1, 0, 0, 0)]    # x+s <= 1-delta
    if case == 'A': c += [F(2*(2-t), -4, -1, 0, 0, 0), F(2*(2-t), -4, 0, -2, 0, -1), F(2-t, -2, 0, -1, 0, 0)]
    if case == 'B': c += [F(2*(2-t), -4, -1, 0, 0, 0), F(0, -1, 0, 1, 0, 1)]
    return c
# ---------- linear tests on profiles (p,q,r)
def lin_tests():
    T = {}
    for i, nm in enumerate('pqr'):
        def form(c0, cx, cs, i=i): return tuple([Fr(c0)]+[Fr(cx) if j == i else Fr(cs) for j in range(3)])
        T['K1'+nm] = [form(t, -1, -1), form(3*t-1, -2, 0), form(3*t-1, 0, -3)]
        T['K2'+nm] = [form(-t, 1, 1), form(t, 0, -1), form(3*t-1, -2, 0), form(7*t-2, -4, -3), form(4*t-1, -2, -3)]
    T['adB'] = [F(-t, 1, 1, 1), F(Fr(1, 2), 0, -1, -1), F(1-dl, -1, -1, -1), F(t-1-ETA, 1, 0, -1)]
    T['adBx'] = [F(-1-ETA, 1, 1, 1), F(t-1-ETA, 1, 0, -1)]
    T['adC'] = [F(-t, 1, 1, 1), F(Fr(1, 2), -1, 0, -1), F(1-dl, -1, -1, -1), F(t-1-ETA, 0, 1, -1)]
    T['adC2'] = [F(-t, 1, 1, 1), F(Fr(11, 20), -1, 0, -1), F(1-dl, -1, -1, -1), F(t-1-ETA, 0, 1, -1), F(-Fr(2, 5), 0, 1, 0)]
    T['adCx'] = [F(-1-ETA, 1, 1, 1), F(t-1-ETA, 0, 1, -1), F(t, -1, 0, -1)]
    return T
LIN = lin_tests()
# ---------- boards
E6 = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)]         # atoms P1,P2,P3,Q1,Q2,Q3
def mass6(z): p, q, r = z; return [r, q, p, 1-q-p, 1-r-p, 1-r-q]
E5 = [(0, 4), (0, 3), (0, 2), (1, 2), (4, 5)]                 # atoms W, P', G, Phi, P12, G12
def mass5(z): x, s, w, g, hh = z; return [w, x-w, g, 1-s-g, s, hh]
def ev(c, z): return c[0]+sum(a*x for a, x in zip(c[1:], z))
def vertices(C, n):
    A = np.array([[float(x) for x in c[1:]] for c in C]); b0 = np.array([float(c[0]) for c in C])
    pts = {}
    for S in itertools.combinations(range(len(C)), n):
        M = A[list(S)]
        if abs(np.linalg.det(M)) < 1e-10: continue
        z = np.linalg.solve(M, -b0[list(S)])
        if np.all(A @ z + b0 >= -1e-8): pts.setdefault(tuple(np.round(z, 7)), S)
    out = []
    for zf, S in pts.items():
        # exact solve on the subset S
        M = [[c[j+1] for j in range(n)] for c in (C[i] for i in S)]; rhs = [-C[i][0] for i in S]
        z = gauss(M, rhs)
        assert all(ev(c, z) >= 0 for c in C), 'exact vertex infeasible'
        out.append(tuple(z))
    return sorted(set(out))
def gauss(M, rhs):
    n = len(M); A = [row[:]+[r] for row, r in zip(M, rhs)]
    for i in range(n):
        piv = next(k for k in range(i, n) if A[k][i] != 0); A[i], A[piv] = A[piv], A[i]
        for k in range(n):
            if k != i and A[k][i] != 0:
                f = A[k][i]/A[i][i]; A[k] = [x-f*y for x, y in zip(A[k], A[i])]
    return [A[i][n]/A[i][i] for i in range(n)]
def pattern_ok(pat, E, m, s):
    assert len(pat) == len(m) and all(pat[a] for a in range(len(m))), 'some atom has no mask (needed for the rounding step)'
    assert all(0 < S < (1 << s) for P in pat for S in P)
    for u, v in E:
        for S in pat[u]:
            for T in pat[v]:
                assert S & T, 'pattern not cross-intersecting'
    act = [a for a in range(len(m)) if m[a] > 0]   # STRICT (round 9)
    for a in act: assert pat[a], 'atom without masks'
    var = [(a, S) for a in act for S in pat[a]]
    nv = len(var)+1
    A_ub = []; b_ub = []
    for j in range(s):
        row = [1.0 if (S >> j) & 1 else 0.0 for a, S in var]+[-1.0]; A_ub.append(row); b_ub.append(0.0)
    A_eq = []; b_eq = []
    for a in act:
        A_eq.append([1.0 if aa == a else 0.0 for aa, S in var]+[0.0]); b_eq.append(float(m[a]))
    res = linprog([0]*(nv-1)+[1], A_ub=A_ub, b_ub=b_ub, A_eq=A_eq or None, b_eq=b_eq or None, bounds=[(0, None)]*nv, method='highs')
    if res.status != 0: return False
    load = [Fr(0)]*s
    for a in act:
        vals = {S: Fr(res.x[i]).limit_denominator(10**8) for i, (aa, S) in enumerate(var) if aa == a}
        vals = {S: x for S, x in vals.items() if x > 0}; tot = sum(vals.values())
        if tot == 0: return False
        for S, x in vals.items():
            y = x*m[a]/tot
            for j in range(s):
                if (S >> j) & 1: load[j] += y
    return max(load) <= t
def check(fn):
    D = pickle.load(open(fn, 'rb')); name = D['name']; assert D['t'] == t
    assert not D['left'], 'uncovered cells'
    if name.startswith('prof_'):
        root = prof_root(name[5:]); n = 3; E, mass, s = E6, mass6, 6
    else:
        EXP = {'rep0': ('A', Fr(1, 2), b, Fr(1, 2)), 'rep1': ('A', Fr(43, 100), Fr(1, 2), Fr(1, 2)), 'rep2': ('B', Fr(43, 100), Fr(1, 2), Fr(3, 5)),
               'rep3': ('C', Fr(71, 200), Fr(187, 400), Fr(1, 2)), 'rep4': ('C', Fr(2, 5), Fr(187, 400), Fr(11, 20))}
        assert tuple(D['extra']) == EXP[name], 'unexpected reply region'
        case, plo, phi, smax = D['extra']; root = rep_root(case, plo, phi, smax); n = 5; E, mass, s = E5, mass5, 5
    leaves = D['leaves']
    # coverage: trie of paths
    paths = [tuple(p) for p, _ in leaves]
    def node_ok(prefix):
        kids = {}
        for p in paths:
            if len(p) > len(prefix) and p[:len(prefix)] == prefix: kids.setdefault(p[len(prefix)], []).append(p)
        if prefix in paths:
            assert not kids, 'leaf with children'; return 1
        assert kids, 'dangling node'
        fs = list(kids)
        if len(fs) == 2:
            assert tuple(-x for x in fs[0]) == fs[1], 'children not complementary'
        else:
            assert len(fs) == 1
            V = vertices(root+list(prefix), n)
            assert all(ev(fs[0], v) >= 0 for v in V), 'single child does not cover node'
        return sum(node_ok(prefix+(f,)) for f in fs)
    assert node_ok(()) == len(set(paths)) == len(paths)
    nv = 0
    for path, test in leaves:
        V = vertices(root+list(path), n); nv += len(V)
        if isinstance(test, str):
            assert name.startswith('prof_'), 'linear test on reply board'
            for v in V:
                assert all(ev(f, v) >= 0 for f in LIN[test]), ('linear test fails', test, v)
        else:
            for v in V:
                assert pattern_ok(test, E, mass(v), s), ('pattern fails', [float(x) for x in v])
    print(fn, 'OK', len(leaves), 'leaves', nv, 'vertices checked', [x if isinstance(x, str) else 'pat' for _, x in leaves])
for fn in sys.argv[1:]: check(fn)
