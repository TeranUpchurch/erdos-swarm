# Round 10: INDEPENDENT checker of the cert10f_*.pkl trees (f(k,9) <= tau0 k + O(1) with light threshold dl).
# usage: python verify10.py tnum tden dlnum dlden
# Re-encodes every root region, linear test and board from the mathematics (imports no search code), re-enumerates leaf vertices
# exactly, checks coverage by complementary splits, checks every leaf test at every vertex in exact rationals (patterns: strict,
# every atom of positive mass is split over its masks), and checks that each profile test region lies in the profile
# constraints of the reply root it relies on.
import pickle, itertools, sys
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
t = Fr(int(sys.argv[1]), int(sys.argv[2])); dl = Fr(int(sys.argv[3]), int(sys.argv[4]))
tag = '%s_%s_%s_%s' % tuple(sys.argv[1:5])
lam = (2-t)/3; b = 1-2*t/3; H = Fr(1, 2); BNL = Fr(6, 100); QNL = Fr(3, 10); BM2 = Fr(3, 50)
assert dl < b and dl <= lam
def F(*a): return tuple(Fr(x) for x in a)
def box(lo, hi):
    out = []
    for i in range(len(lo)):
        e = [Fr(0)]*(len(lo)+1); e[0] = -Fr(lo[i]); e[i+1] = Fr(1); out.append(tuple(e))
        e = [Fr(0)]*(len(lo)+1); e[0] = Fr(hi[i]); e[i+1] = Fr(-1); out.append(tuple(e))
    return out
def ev(c, z): return c[0]+sum(a*x for a, x in zip(c[1:], z))
# ---------------- affine forms in n variables: lists [c0, c1..cn]
def V(n, i): return [Fr(0)]+[Fr(int(j == i)) for j in range(n)]
def C(n, c): return [Fr(c)]+[Fr(0)]*n
def lc(*terms):     # lc((k, form), ...)
    n = len(terms[0][1]); return tuple(sum(Fr(k)*f[i] for k, f in terms) for i in range(n))
def ge(f): return tuple(f)    # constraint f >= 0
# ---------------- profile pieces, z = (p, q, r) = (|E1E2|, |E1E3|, |E2E3|)
def prof_root(name):
    if name == 'light': return box([0, 0, 0], [dl, dl, dl])+[F(0, 0, 1, -1), F(0, 1, -1, 0)]
    if name == 'B':  return box([max(lam, dl), 0, 0], [b, dl, dl])+[F(2-t, -2, -1, 0), F(0, 0, 1, -1)]
    if name == 'LL': return box([dl, 0, 0], [lam, dl, dl])+[F(0, 0, 1, -1)]
    if name == 'LH': return box([dl, dl, 0], [lam, 1, dl])+[F(0, -1, 1, 0), F(1-t/2, -H, -1, 0)]
    if name == 'HH': return box([dl, dl, dl], [lam, 1, 1])+[F(0, -1, 0, 1), F(0, 0, 1, -1), F(1-t/2, -H, -1, 0)]
DBOX = [(Fr(23, 50), Fr(49, 100), Fr(8, 25), Fr(8, 25)), (Fr(47, 100), Fr(12, 25), Fr(1, 5), Fr(19, 100)),
        (Fr(9, 20), Fr(47, 100), Fr(1, 5), Fr(1, 5)), (Fr(12, 25), Fr(27, 50), Fr(1, 5), Fr(1, 5))]
NBOX = {'N2b': (Fr(87, 200), Fr(12, 25), Fr(3, 10), Fr(3, 50)), 'N2c': (Fr(47, 100), Fr(12, 25), Fr(1, 5), Fr(1, 50)),
        'N2d': (Fr(12, 25), Fr(1), Fr(1, 5), Fr(1, 25))}
def lin_tests(piece):
    T = {}
    for i, nm in enumerate('pqr'):
        def form(c0, cx, cs, i=i): return tuple([Fr(c0)]+[Fr(cx) if j == i else Fr(cs) for j in range(3)])
        T['K1'+nm] = ([form(t, -1, -1), form(3*t-1, -2, 0), form(3*t-1, 0, -3)], None)
        T['K2'+nm] = ([form(-t, 1, 1), form(t, 0, -1), form(3*t-1, -2, 0), form(7*t-2, -4, -3), form(4*t-1, -2, -3)], None)
    M1 = [F(t-1, 0, 1, -1), F(t-1, 0, 1, 0)]                    # r <= q+t-1, q >= 1-t
    N1 = [F(t-1, 1, 0, -1), F(-Fr(1, 20), 0, 1, 0)]             # r <= p+t-1, q >= 1/20
    N2L = [F(1-t, -1, 0, 1), F(t-1+BNL, 1, 0, -1), F(-QNL, 0, 1, 0)]   # p+t-1 <= r <= p+t-1+BNL, q >= QNL
    if piece == 'light': T.update(M1=(M1, 'M1L'), N1=(N1, 'N1L'), N2=(N2L, 'N2L'))
    if piece == 'LL': T.update(M1=(M1, 'M1'), N1=(N1, 'N1'), N2=(N2L, 'N2LL'))
    if piece == 'LH': T.update(M1=(M1, 'M1'), M2=([F(1-t, 0, -1, 1), F(t-1+BM2, 0, 1, -1)], 'M2'))
    if piece == 'HH': T.update(M1=(M1, 'M1'))
    if piece == 'B':
        T.update(M1=(M1, 'M1'), N1=(N1, 'N1'))
        for nm, (a, b_, c, bn) in NBOX.items():
            T[nm] = ([F(-a, 1, 0, 0), F(b_, -1, 0, 0), F(-c, 0, 1, 0), F(1-t, -1, 0, 1), F(t-1+bn, 1, 0, -1)], 'X_'+nm)
        for i, (a, b_, c, d) in enumerate(DBOX):
            T['D%d' % i] = ([F(-a, 1, 0, 0), F(b_, -1, 0, 0), F(-c, 0, 1, 0), F(-d, 0, 0, 1), F(1-t, -1, 0, 1)], ('X_D%dc' % i, 'X_D%dd' % i))
    return T
# ---------------- boards
E6 = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)]       # atoms P1,P2,P3,Q1,Q2,Q3 of a triple (P_i x P_j, P_i x Q_i)
def mass6(x, y, z): return [x, y, z, 1-y-z, 1-x-z, 1-x-y]    # P1,P2,P3 sizes x,y,z (P3 = A cap B, etc.)
E5 = [(0, 4), (0, 3), (0, 2), (1, 2), (4, 5)]               # W,B\W,G_B,Phi,A,N  (lemmas M1, N1)
E8 = [(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 4), (2, 5), (2, 7), (5, 6)]   # W,B\W,K,R cap S,priv E',A,N,priv hub (N2, M2)
E10 = [(0, 2), (0, 3), (1, 2), (2, 4), (0, 4), (0, 8), (0, 9), (1, 8), (2, 5), (2, 6), (3, 5), (4, 7)]   # lemma D
def massM1(z): p, q, w, g, n = z; return [w, q-w, g, 1-p-g, p, n]
def massN1(z): q, p, w, g, n = z; return [w, p-w, g, 1-q-g, q, n]
def massN2(z): q, p, r, w, n = z[:5]; return [w, p-w, r-(t+p-1), t+p-1, 1-q-r, q, n, 1-q-p]
def massM2(z): p, q, r, w, n = z; return [w, q-w, r-(t+q-1), t+q-1, 1-p-r, p, n, 1-p-q]
def massD(z): q, p, r, w, k, g1, g2, g3 = z; return [w, p-w, k, r-k, q, g1, 1-p-q-g1, g2, g3, 1-q-r-g3]
# ---------------- reply roots.  Each returns (n, constraints, boards, derived) ; boards[i] = (E, massfn, rows); derived = triple sizes fn or None
def rep_root(name, opt=None):
    n5 = 5
    if name in ('M1', 'M1L'):   # z = (p,q,w,g,n)
        if name == 'M1':
            c = box([dl, 0, 0, 0, 0], [b, 1, 1, 1, 1])+[F(1-t/2, -H, -1, 0, 0, 0), F(2-t, -2, -1, 0, 0, 0)]   # q <= h(p), q <= d(p)
        else:
            c = box([1-t, 0, 0, 0, 0], [dl, 1, 1, 1, 1])+[F(0, 1, -1, 0, 0, 0)]                                 # q <= p (light, lex order)
        c += [F(t-1, 0, 1, 0, 0, 0),        # q >= 1-t
              F(0, 0, 1, -1, 0, 0),         # w <= q (W = G cap P2 minus a point)
              F(0, 0, -1, 0, 1, 0),         # g >= q (extremality / lex-min)
              F(2-t, -1, -1, 0, -1, 0),     # g <= |Q2 \ S2| = 2-t-p-q
              F(1, 0, 0, -1, -1, -1)]       # w+g+n <= |G|
        return 5, c, [(E5, massM1, 5)], None, (0, 1, None)
    if name in ('N1', 'N1L'):   # z = (q,p,w,g,n)
        if name == 'N1':
            c = box([Fr(1, 20), dl, 0, 0, 0], [dl, b, dl, 1, 1])+[F(2-t, -1, -2, 0, 0, 0), F(2-t, 0, -2, -1, 0, 0)]  # q <= d(p), w <= d(p)
        else:
            c = box([Fr(1, 20), 1-t, 0, 0, 0], [dl, dl, dl, 1, 1])+[F(0, -1, 1, 0, 0, 0)]                          # q <= p
        c += [F(0, 0, 1, -1, 0, 0),         # w <= p
              F(0, 0, -1, 0, 1, 0),         # g >= p (G close to E3: Claim A / lex-min)
              F(2-t, -1, -1, 0, -1, 0),     # g <= |Q3 \ S3| = 2-t-p-q
              F(1, 0, 0, -1, -1, -1)]
        return 5, c, [(E5, massN1, 5)], None, (1, 0, None)
    if name in ('N2L', 'N2LL'):  # z = (q,p,r,w,n), S3 inside P1
        if name == 'N2L': c = box([QNL, max(QNL, 1-t), 0, 0, 0], [dl, dl, dl, dl, 1])+[F(0, -1, 1, 0, 0, 0), F(0, 0, 1, 0, -1, 0)]   # q <= p, w <= p
        else: c = box([QNL, dl, 0, 0, 0], [dl, lam, dl, dl, 1])                                                                      # w <= dl (gap)
        c += [F(1-t, 0, -1, 1, 0, 0),       # r >= t+p-1
              F(t-1+BNL, 0, 1, -1, 0, 0),   # r <= t+p-1+BNL
              F(1, 0, -1, 0, -1, -1),       # w+n <= 1-p  (|G cap E3| >= p)
              F(1, 0, -1, -1, 0, -1),       # n <= |Q2| = 1-p-r
              F(1, -1, -1, 0, 0, 0), F(1, -1, 0, -1, 0, 0), F(0, 1, 0, -1, 0, 0)]   # |Q1|, |Q3| >= 0, q >= r
        return 5, c, [(E8, massN2, 5)], None, (1, 0, 2)
    if name == 'M2':   # z = (p,q,r,w,n), S2 inside P1, piece LH
        c = box([dl, dl, 0, 0, 0], [lam, 1, dl, 1, 1])+[
            F(1-t, 0, -1, 1, 0, 0), F(t-1+BM2, 0, 1, -1, 0, 0),     # q+t-1 <= r <= q+t-1+BM2
            F(1, 0, -1, 0, -1, -1),         # w+n <= 1-q (|G cap E2| >= q, extremality)
            F(1, 0, -1, -1, 0, -1),         # n <= |Q3| = 1-q-r
            F(1, -1, -1, 0, 0, 0), F(1, -1, 0, -1, 0, 0),
            F(0, -1, 1, 0, 0, 0), F(1-t/2, -H, -1, 0, 0, 0), F(0, 0, 1, 0, -1, 0)]   # q >= p, q <= h(p), w <= q
        return 5, c, [(E8, massM2, 5)], None, (0, 1, 2)
    if name.startswith('X_N2'):   # z = (q,p,r,w,n,T), T = |G cap E3|; derived triple (E1,E3,G) sizes (T, q, w)
        a, b_, cq, bn = NBOX[name[2:]]
        c = box([cq, max(lam, dl, a), 0, 0, 0, 0], [dl, min(b, b_), dl, dl, 1, 1])+[
            F(1-t, 0, -1, 1, 0, 0, 0),      # k = r-(t+p-1) >= 0
            F(t-1+bn, 0, 1, -1, 0, 0, 0),   # k <= bn
            F(1, -1, -1, 0, 0, 0, 0), F(1, -1, 0, -1, 0, 0, 0),
            F(1, 0, 0, 0, -1, -1, -1),      # w+n+T <= |G|
            F(0, 0, -1, 0, 0, 0, 1),        # T >= p (G close to E3)
            F(2-t, -1, -1, 0, 0, 0, -1),    # T <= |E3 \ (P2 u S3)| = 2-t-p-q
            F(1, 0, -1, -1, 0, -1, 0),      # n <= |Q2| = 1-p-r
            F(0, 1, 0, -1, 0, 0, 0),        # q >= r
            F(2-t, -1, -2, 0, 0, 0, 0),     # q <= d(p) (piece B)
            F(2-t, 0, -2, 0, -1, 0, 0)]     # w <= d(p) (G distant from E1, Step 2)
        return 6, c, [(E8, massN2, 5), (E6, None, 6)], (lambda z: (z[5], z[0], z[3])), (1, 0, 2)
    if name.startswith('X_D'):    # z = (q,p,r,w,k,g1,g2,g3); derived triple (E1,E3,G) sizes (k+g3, q, w+g1)
        i = int(name[3]); ty = name[4]; a, b_, cq, cr = DBOX[i]
        c = box([cq, max(lam, dl, a), cr, 0, 0, 0, 0, 0], [dl, min(b, b_), dl, 1, 1, 1, 1, 1])+[
            F(2-t, -1, -2, 0, 0, 0, 0, 0, 0),     # q <= d(p)
            F(0, 1, 0, -1, 0, 0, 0, 0, 0),        # q >= r
            F(1, -1, -1, 0, 0, 0, -1, 0, 0),      # g1 <= |Q1| = 1-p-q
            F(1, 0, -1, -1, 0, 0, 0, -1, 0),      # g2 <= |Q2| = 1-p-r
            F(1, -1, 0, -1, 0, 0, 0, 0, -1),      # g3 <= |Q3| = 1-q-r
            F(-1, 1, 2, 0, -1, 0, 0, 0, 0),       # w <= |P3| - (1-p-q) = 2p+q-1
            F(1-t, 0, -1, 1, 0, -1, 0, 0, 0),     # k <= r-(t+p-1)  (S3 inside P1)
            F(1, 0, 0, 0, -1, -1, -1, -1, -1),    # w+k+g1+g2+g3 <= |G|
            F(2-t, 0, -2, 0, -1, 0, -1, 0, 0),    # w+g1 = |G cap E1| <= d(p) (distant, Step 2)
            F(0, 0, -1, 0, 0, 1, 0, 0, 1)]        # k+g3 = |G cap E3| >= p (close, Claim A)
        c.append(F(0, 0, -1, 0, 1, 1, 0, 1, 0) if ty == 'c' else F(2-t, 0, -2, 0, -1, -1, 0, -1, 0))   # E2: close / distant
        return 8, c, [(E10, massD, 5), (E6, None, 6)], (lambda z: (z[4]+z[7], z[0], z[3]+z[5])), (1, 0, 2)
# ---------------- exact vertex enumeration, patterns, coverage (as verify9)
def gauss(M, rhs):
    n = len(M); A = [row[:]+[r] for row, r in zip(M, rhs)]
    for i in range(n):
        piv = next(k for k in range(i, n) if A[k][i] != 0); A[i], A[piv] = A[piv], A[i]
        for k in range(n):
            if k != i and A[k][i] != 0:
                f = A[k][i]/A[i][i]; A[k] = [x-f*y for x, y in zip(A[k], A[i])]
    return [A[i][n]/A[i][i] for i in range(n)]
def vertices(C, n):
    """exact double description: start from the box given by the first 2n constraints (lo_i <= z_i <= hi_i, as built by box()),
    then intersect with each further half-space; new vertices on edges (u,v) found by the combinatorial adjacency test
    (u, v adjacent iff no third vertex is tight on all constraints tight at both u and v; Fukuda-Prodon 1996, Prop. 7)."""
    lo = [-C[2*i][0] for i in range(n)]; hi = [C[2*i+1][0] for i in range(n)]
    for i in range(n): assert C[2*i][1+i] == 1 and C[2*i+1][1+i] == -1 and sum(x != 0 for x in C[2*i][1:]) == 1
    Vs = [tuple(v) for v in itertools.product(*[(lo[i], hi[i]) if lo[i] != hi[i] else (lo[i],) for i in range(n)])]
    if any(lo[i] > hi[i] for i in range(n)): return []
    used = C[:2*n]
    for c in C[2*n:]:
        val = [ev(c, v) for v in Vs]
        if all(x >= 0 for x in val): used = used+[c]; continue
        Z = [frozenset(j for j, d in enumerate(used) if ev(d, v) == 0) for v in Vs]
        pos = [i for i, x in enumerate(val) if x > 0]; neg_ = [i for i, x in enumerate(val) if x < 0]
        new = [Vs[i] for i, x in enumerate(val) if x >= 0]
        for i in pos:
            for j in neg_:
                com = Z[i] & Z[j]
                if len(com) < n-1: continue
                if any(l != i and l != j and com <= Z[l] for l in range(len(Vs))): continue
                a, b_ = val[i], -val[j]; new.append(tuple((x*b_+y*a)/(a+b_) for x, y in zip(Vs[i], Vs[j])))
        Vs = sorted(set(new)); used = used+[c]
        if not Vs: return []
    for v in Vs: assert all(ev(c, v) >= 0 for c in C)
    return Vs
def vertices_bf(C, n):
    A = np.array([[float(x) for x in c[1:]] for c in C]); b0 = np.array([float(c[0]) for c in C]); pts = {}
    # prune constraints: keep those that are not implied loosely (all kept; brute force)
    for S in itertools.combinations(range(len(C)), n):
        M = A[list(S)]
        if abs(np.linalg.det(M)) < 1e-12: continue
        z = np.linalg.solve(M, -b0[list(S)])
        if np.all(A @ z+b0 >= -1e-8): pts.setdefault(tuple(np.round(z, 9)), S)
    out = set()
    for zf, S in pts.items():
        z = tuple(gauss([[C[i][j+1] for j in range(n)] for i in S], [-C[i][0] for i in S]))
        if all(ev(c, z) >= 0 for c in C): out.add(z)
    return sorted(out)
def pattern_ok(pat, E, m, s):
    assert len(pat) == len(m) and all(pat[a] for a in range(len(m))), 'atom without masks'
    assert all(0 < S < (1 << s) for P in pat for S in P)
    for u, v in E:
        for S in pat[u]:
            for T in pat[v]: assert S & T, 'pattern not cross-intersecting'
    if any(x < 0 for x in m): return False
    act = [a for a in range(len(m)) if m[a] > 0]
    var = [(a, S) for a in act for S in pat[a]]; nv = len(var)+1
    A_ub = [[1.0 if (S >> j) & 1 else 0.0 for a, S in var]+[-1.0] for j in range(s)]
    A_eq = [[1.0 if aa == a else 0.0 for aa, S in var]+[0.0] for a in act]
    res = linprog([0]*(nv-1)+[1], A_ub=A_ub, b_ub=[0.0]*s, A_eq=A_eq or None, b_eq=[float(m[a]) for a in act] or None,
                  bounds=[(0, None)]*nv, method='highs')
    if res.status != 0: return False
    load = [Fr(0)]*s
    for a in act:
        vals = {S: Fr(res.x[i]).limit_denominator(10**8) for i, (aa, S) in enumerate(var) if aa == a}
        vals = {S: x for S, x in vals.items() if x > 0}; tot = sum(vals.values())
        if tot == 0: return False
        for S, x in vals.items():
            for j in range(s):
                if (S >> j) & 1: load[j] += x*m[a]/tot
    return max(load) <= t
def covered(paths, root, n):
    def node(prefix):
        kids = {}
        for p in paths:
            if len(p) > len(prefix) and p[:len(prefix)] == prefix: kids.setdefault(p[len(prefix)], []).append(p)
        if prefix in paths:
            assert not kids, 'leaf with children'; return 1
        assert kids, 'dangling node'
        fs = list(kids)
        if len(fs) == 2: assert tuple(-x for x in fs[0]) == fs[1], 'children not complementary'
        else:
            assert len(fs) == 1; assert all(ev(fs[0], v) >= 0 for v in vertices(root+list(prefix), n)), 'single child'
        return sum(node(prefix+(f,)) for f in fs)
    assert node(()) == len(set(paths)) == len(paths)
def K_ok(name, sizes):   # Theorem K for a triple with pair sizes (any index), name 'K1' / 'K2' + index
    x = sizes[int(name[2])]; s = sum(sizes)-x
    if name[:2] == 'K1': return x+s <= t and 2*x <= 3*t-1 and 3*s <= 3*t-1
    return s <= t <= x+s and 2*x <= 3*t-1 and 4*x+3*s <= 7*t-2 and 2*x+3*s <= 4*t-1
def load(fn):
    D = pickle.load(open('cert10f_%s_%s.pkl' % (fn, tag), 'rb')); assert D['t'] == t and D['dl'] == dl and D['name'] == fn
    assert not D['left'], ('uncovered cells', fn); return D
def check_prof(piece):
    D = load('P_'+piece); root = prof_root(piece); T = lin_tests(piece); covered([tuple(p) for p, _ in D['leaves']], root, 3)
    used = {}; nv = 0
    for path, test in D['leaves']:
        Vs = vertices(root+list(path), 3); nv += len(Vs)
        if isinstance(test, str):
            forms, rep = T[test]
            for v in Vs: assert all(ev(f, v) >= 0 for f in forms), ('linear test fails', piece, test, v)
            if rep: used.setdefault(test, []).append(root+list(path))
        else:
            bi, pat = test; assert bi == 0
            for v in Vs: assert pattern_ok(pat, E6, mass6(v[2], v[1], v[0]), 6), ('pattern fails', piece, v)
    print('P_'+piece, 'OK', len(D['leaves']), 'leaves', nv, 'vertices', sorted(used), flush=True)
    return {k: (T[k][1], cells) for k, cells in used.items()}
def check_rep(fn):
    D = load(fn); n, root, boards, der, pos = rep_root(fn[2:] if fn.startswith('R_') else fn)
    covered([tuple(p) for p, _ in D['leaves']], root, n); nv = 0
    for path, test in D['leaves']:
        Vs = vertices(root+list(path), n); nv += len(Vs)
        if isinstance(test, str):
            assert der is not None and test[:2] in ('K1', 'K2')
            assert any(all(K_ok(test[:2]+str(i), der(v)) for v in Vs) for i in range(3)), ('K test fails', fn)
            continue
        if fn.startswith('R_'): bi, pat = 0, test
        else: bi, pat = test
        E, mf, s = boards[bi]
        for v in Vs:
            m = mf(v) if mf else mass6(*der(v))
            assert pattern_ok(pat, E, m, s), ('pattern fails', fn, bi, [float(x) for x in v])
    print(fn, 'OK', len(D['leaves']), 'leaves', nv, 'vertices', flush=True)
    return root, n, pos
def proj_check(rep, cells, info):
    """every profile in the test cells satisfies the profile-only constraints of the reply root"""
    root, n, pos = info; inv = {st: pr for pr, st in enumerate(pos) if st is not None}; k = 0
    for c in root:
        if any(c[1+i] != 0 for i in range(n) if i not in inv): continue
        f = [c[0], Fr(0), Fr(0), Fr(0)]
        for st, pr in inv.items(): f[1+pr] += c[1+st]
        k += 1
        for C in cells:
            for v in vertices(C, 3): assert ev(f, v) >= 0, ('profile outside reply root', rep, [float(x) for x in v], c)
    return k
if __name__ == '__main__':
    need = {}
    for piece in ('light', 'B', 'LL', 'LH', 'HH'):
        for test, (rep, cells) in check_prof(piece).items():
            for r in (rep if isinstance(rep, tuple) else (rep,)): need.setdefault('R_'+r if not r.startswith('X_') else r, []).extend(cells)
    for fn in sorted(need):
        info = check_rep(fn); k = proj_check(fn, need[fn], info)
        print('   projection OK:', len(need[fn]), 'profile cells inside the', k, 'profile-only constraints of', fn, flush=True)
    print('ALL OK at t =', t, 'dl =', dl)
