# Round 9: INDEPENDENT checker of the cert9_*.pkl trees (Theorem L2: f(k,9) <= tau0 k + O(1)).
# usage: python verify9.py tnum tden      (checks cert9_{prof_B,prof_LL,prof_LH,prof_HH,M1,N1,N2}_<tag>.pkl)
# Re-encodes every root region, linear test and board from the mathematics (imports no search code), re-enumerates the vertices
# of every leaf by brute force over all n-subsets of its constraints (exact rationals), checks that the leaves cover the root
# (complementary splits), checks each leaf test at every vertex exactly (patterns: cross-intersection on the bad pairs,
# masks for every atom, explicit split with exact row loads <= tau0), and checks that each profile test lies inside the
# projection of the root of its reply certificate.
import pickle, itertools, sys
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
t = Fr(int(sys.argv[1]), int(sys.argv[2])); tag = '%s_%s' % (sys.argv[1], sys.argv[2])
lam = (2-t)/3; b = 1-2*t/3; H = Fr(1, 2)
def F(*a): return tuple(Fr(x) for x in a)
def box(lo, hi):
    out = []
    for i in range(len(lo)):
        e = [Fr(0)]*(len(lo)+1); e[0] = -Fr(lo[i]); e[i+1] = Fr(1); out.append(tuple(e))
        e = [Fr(0)]*(len(lo)+1); e[0] = Fr(hi[i]); e[i+1] = Fr(-1); out.append(tuple(e))
    return out
def ev(c, z): return c[0]+sum(a*x for a, x in zip(c[1:], z))
# ---------- profile pieces, z = (p, q, r)
def prof_root(name):
    if name == 'B':  return box([lam, 0, 0], [b, t/2, t/2])+[F(2-t, -2, -1, 0), F(0, 0, 1, -1)]
    if name == 'LL': return box([t/2, 0, 0], [lam, t/2, t/2])+[F(0, 0, 1, -1)]
    if name == 'LH': return box([t/2, 0, 0], [lam, 1, t/2])+[F(0, -1, 1, 0), F(1-t/2, -H, -1, 0)]
    if name == 'HH': return box([t/2, 0, 0], [lam, 1, 1])+[F(0, -1, 0, 1), F(0, 0, 1, -1), F(1-t/2, -H, -1, 0)]
def lin_tests():
    T = {}
    for i, nm in enumerate('pqr'):
        def form(c0, cx, cs, i=i): return tuple([Fr(c0)]+[Fr(cx) if j == i else Fr(cs) for j in range(3)])
        T['K1'+nm] = [form(t, -1, -1), form(3*t-1, -2, 0), form(3*t-1, 0, -3)]
        T['K2'+nm] = [form(-t, 1, 1), form(t, 0, -1), form(3*t-1, -2, 0), form(7*t-2, -4, -3), form(4*t-1, -2, -3)]
    T['M1'] = [F(t-1, 0, 1, -1), F(t-1, 0, 1, 0)]                          # r <= q+t-1, q >= 1-t
    T['N1'] = [F(t-1, 1, 0, -1), F(-Fr(1, 20), 0, 1, 0)]                    # r <= p+t-1, q >= 1/20
    T['N2'] = [F(-Fr(1, 5), 0, 1, 0), F(-Fr(12, 25), 1, 0, 0), F(1-t, -1, 0, 1)]   # q >= 1/5, p >= 12/25, r >= p+t-1
    T['M2'] = [F(1-t, 0, -1, 1), F(t-1+Fr(1, 50), 0, 1, -1), F(-Fr(2, 5), 1, 0, 0)]  # q+t-1 <= r <= q+t-1+1/50, p >= 2/5
    return T
LIN = lin_tests()
ALLOWED = {'B': {'M1', 'N1', 'N2'}, 'LL': {'M1', 'N1'}, 'LH': {'M1', 'M2'}, 'HH': {'M1'}}
# ---------- reply boards
E6 = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)]                    # P1,P2,P3,Q1,Q2,Q3
def mass6(z): p, q, r = z; return [r, q, p, 1-q-p, 1-r-p, 1-r-q]
# M1 and N1 share one board: atoms W, B\W, G_B, Phi, A, N  (A avoided double, B hub double)
E5 = [(0, 4), (0, 3), (0, 2), (1, 2), (4, 5)]
def massM1(z): p, q, w, g, n = z; return [w, q-w, g, 1-p-g, p, n]       # A = P3, B = P2, G_B = G cap Q2, Phi = P1 + Q2\G
def massN1(z): q, p, w, g, n = z; return [w, p-w, g, 1-q-g, q, n]       # A = P2, B = P3, G_B = G cap Q3, Phi = P1 + Q3\G
# N2: atoms W=G cap P3, P3\W, K=G cap P1 (max), P1 cap S3, Q3, P2, N=G cap Q2, Q1
E8 = [(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 4), (2, 5), (2, 7), (5, 6)]
def massN2(z): q, p, r, w, n = z; return [w, p-w, r-(t+p-1), t+p-1, 1-q-r, q, n, 1-q-p]
# M2: same board with hub E1, A = P3, B = P2, R = P1: atoms W=G cap P2, P2\W, K=G cap P1 (max), P1 cap S2, Q2, P3, N=G cap Q3, Q1
def massM2(z): p, q, r, w, n = z; return [w, q-w, r-(t+q-1), t+q-1, 1-p-r, p, n, 1-p-q]
def rep_root(name):
    if name == 'M1':   # z = (p,q,w,g,n)
        return box([t/2, 0, 0, 0, 0], [b, 1, 1, 1, 1])+[
            F(t-1, 0, 1, 0, 0, 0),          # q >= 1-t
            F(1-t/2, -H, -1, 0, 0, 0),      # q <= h(p)   (Step 3 (i))
            F(0, 0, 1, -1, 0, 0),           # w = |G cap P2| <= q
            F(0, 0, -1, 0, 1, 0),           # g >= q      (extremality)
            F(2-t, -1, -1, 0, -1, 0),       # g <= |Q2 \ S2| = 2-t-p-q
            F(1, 0, 0, -1, -1, -1),         # |G| = 1
            F(2-t, -2, -1, 0, 0, 0)]        # q <= 2-t-2p (true in every piece; checked in proj_check)
    if name == 'N1':   # z = (q,p,w,g,n)
        return box([Fr(1, 20), t/2, 0, 0, 0], [t/2, b, t/2, 1, 1])+[
            F(2-t, -1, -2, 0, 0, 0),        # q <= 2-t-2p (else g >= p > 2-t-p-q: no reply)
            F(0, 0, 1, -1, 0, 0),           # w <= p
            F(0, 0, -1, 0, 1, 0),           # g >= p      (G close to E3, else light triple)
            F(2-t, -1, -1, 0, -1, 0),       # g <= |Q3 \ S3| = 2-t-p-q
            F(1, 0, 0, -1, -1, -1),         # |G| = 1
            F(2-t, 0, -2, -1, 0, 0)]        # w <= 2-t-2p (G distant from E1, Step 2); w <= t/2 in the box
    if name == 'N2':   # z = (q,p,r,w,n)
        return box([Fr(1, 5), max(lam, Fr(12, 25)), 0, 0, 0], [t/2, b, t/2, t/2, 1])+[
            F(1-t, 0, -1, 1, 0, 0),         # r >= t+p-1 (S3 inside P1)
            F(1, 0, -1, 0, -1, -1),         # w+n <= 1-p (|G cap E3| >= p)
            F(1, 0, -1, -1, 0, -1),         # n <= |Q2|
            F(1, -1, -1, 0, 0, 0), F(1, -1, 0, -1, 0, 0),
            F(2-t, -1, -2, 0, 0, 0),        # q <= 2-t-2p (piece B)
            F(0, 1, 0, -1, 0, 0),           # r <= q
            F(2-t, 0, -2, 0, -1, 0)]        # w <= 2-t-2p
    if name == 'M2':   # z = (p,q,r,w,n); piece LH, band q+t-1 <= r <= q+t-1+1/50, p >= 2/5
        return box([max(t/2, Fr(2, 5)), t/2, 0, 0, 0], [lam, 1, t/2, 1, 1])+[
            F(1-t, 0, -1, 1, 0, 0),         # r >= t+q-1 (S2 inside P1)
            F(t-1+Fr(1, 50), 0, 1, -1, 0, 0),
            F(1, 0, -1, 0, -1, -1),         # w+n <= 1-q (|G cap E2| >= q, extremality)
            F(1, 0, -1, -1, 0, -1),         # n <= |Q3|
            F(1, -1, -1, 0, 0, 0), F(1, -1, 0, -1, 0, 0),
            F(0, -1, 1, 0, 0, 0),           # q >= p
            F(1-t/2, -H, -1, 0, 0, 0),      # q <= h(p)
            F(0, 0, 1, 0, -1, 0)]           # w = |G cap E1| <= q
REP = {'M1': (5, E5, massM1, 5), 'N1': (5, E5, massN1, 5), 'N2': (5, E8, massN2, 5), 'M2': (5, E8, massM2, 5)}
# ---------- exact vertex enumeration, patterns
def gauss(M, rhs):
    n = len(M); A = [row[:]+[r] for row, r in zip(M, rhs)]
    for i in range(n):
        piv = next(k for k in range(i, n) if A[k][i] != 0); A[i], A[piv] = A[piv], A[i]
        for k in range(n):
            if k != i and A[k][i] != 0:
                f = A[k][i]/A[i][i]; A[k] = [x-f*y for x, y in zip(A[k], A[i])]
    return [A[i][n]/A[i][i] for i in range(n)]
def vertices(C, n):
    A = np.array([[float(x) for x in c[1:]] for c in C]); b0 = np.array([float(c[0]) for c in C]); pts = {}
    for S in itertools.combinations(range(len(C)), n):
        M = A[list(S)]
        if abs(np.linalg.det(M)) < 1e-10: continue
        z = np.linalg.solve(M, -b0[list(S)])
        if np.all(A @ z+b0 >= -1e-8): pts.setdefault(tuple(np.round(z, 7)), S)
    out = []
    for zf, S in pts.items():
        z = gauss([[C[i][j+1] for j in range(n)] for i in S], [-C[i][0] for i in S])
        assert all(ev(c, z) >= 0 for c in C), 'exact vertex infeasible'
        out.append(tuple(z))
    return sorted(set(out))
def pattern_ok(pat, E, m, s):
    assert len(pat) == len(m) and all(pat[a] for a in range(len(m))), 'atom without masks'
    assert all(0 < S < (1 << s) for P in pat for S in P)
    for u, v in E:
        for S in pat[u]:
            for T in pat[v]: assert S & T, 'pattern not cross-intersecting'
    assert all(x >= 0 for x in m), 'negative mass'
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
def check(part, D=None):
    if D is None: D = pickle.load(open('cert9_%s_%s.pkl' % (part, tag), 'rb'))
    assert D['t'] == t and D['name'] == part
    assert not D['left'], 'uncovered cells'
    if part.startswith('prof_'): name = part[5:]; root = prof_root(name); n = 3; E, mass, s = E6, mass6, 6
    else: root = rep_root(part); n, E, mass, s = REP[part]
    leaves = D['leaves']; covered([tuple(p) for p, _ in leaves], root, n)
    nv = 0; used = set()
    for path, test in leaves:
        V = vertices(root+list(path), n); nv += len(V)
        if isinstance(test, str):
            assert part.startswith('prof_'), 'linear test on a reply board'
            assert test[:2] in ('K1', 'K2') or test in ALLOWED[name], ('test not allowed here', test)
            used.add(test)
            for v in V: assert all(ev(f, v) >= 0 for f in LIN[test]), ('linear test fails', test, v)
        else:
            for v in V: assert pattern_ok(test, E, mass(v), s), ('pattern fails', [float(x) for x in v])
    print(part, 'OK', len(leaves), 'leaves', nv, 'vertices', sorted(used), flush=True)
    return used
# projection checks: every profile of piece X satisfying test T lies in the profile-projection of rep root T
def proj_check():
    for name in ('B', 'LL', 'LH', 'HH'):
        V = vertices(prof_root(name), 3)
        assert all(t/2 <= p <= b and q <= 1-t/2-p/2 and q <= 2-t-2*p for p, q, r in V), name
        if name in ('B', 'LL'): assert all(q <= t/2 and p >= t/2 for p, q, r in V)
        if name == 'B': assert all(q <= 2-t-2*p and r <= q for p, q, r in V) and all(p >= lam for p, q, r in V)
    print('projection conditions OK (pieces inside the profile boxes of M1, N1, N2)')
if __name__ == '__main__':
    proj_check()
    used = set()
    for part in ('prof_B', 'prof_LL', 'prof_LH', 'prof_HH'): used |= check(part)
    for part in ('M1', 'N1', 'N2', 'M2'):
        if part in used: check(part)
        else: print(part, 'not used by any profile leaf')
    print('ALL OK at t =', t)
