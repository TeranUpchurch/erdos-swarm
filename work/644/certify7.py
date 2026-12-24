# Round 7: rigorous cell certificates for the profile region of the Theorem-G chain at target t (r = 9).
# usage: python certify7.py T_num T_den piece n depth [tl]
#   piece in B (B_res), LH, HH, LL (region C pieces), see notes round 6/7.
# Profile (p,q,r): p = |E1 cap E2| = p0, q = |E1 cap E3|, r = |E2 cap E3|, q >= r (swap E1,E2).
# Cells: [0,1]^3 grid mapped multilinearly onto the piece; the image of a cell lies in the convex hull of its 8 corner
# images (multilinear interpolation = convex combination of corners). Every test below is convex in the profile:
#   light: max <= t/2 (Theorem C);  K1/K2 for a fixed index (linear inequalities, partial.md Theorem K);
#   static: a fixed mask pattern (allowed masks per atom) is feasible with all six row loads <= t (an LP; its
#   feasible set in mass space is a projection of a polyhedron, hence convex, and masses are affine in the profile).
# So a cell passes if all 8 corners pass the SAME test. Static corners are verified in exact rational arithmetic.
import sys, time, pickle, os
from fractions import Fraction as Fr
from ortools.linear_solver import pywraplp
import ex4
E6 = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)]  # atoms P1,P2,P3,Q1,Q2,Q3 (P_i = E_j cap E_l)
t = Fr(int(sys.argv[1]), int(sys.argv[2])); piece = sys.argv[3]; n = int(sys.argv[4]); depth = int(sys.argv[5])
tl = float(sys.argv[6]) if len(sys.argv) > 6 else 3.0
lam = (2-t)/3; bt = 1-2*t/3; h = lambda p: 1-t/2-p/2
def image(u, v, w):
    """(u,v,w) in [0,1]^3 -> profile (p,q,r) as Fractions, ordered (p0, q, r) with q >= r"""
    if piece == 'B':
        p = lam+(bt-lam)*u; M = 2-t-2*p
        q = M*v; r = q*w
    else:
        p = t/2+(lam-t/2)*u
        if piece == 'LL': q = t/2*v; r = q*w
        elif piece == 'LH': q = p+(h(p)-p)*v; r = t/2*w
        elif piece == 'HH': q = p+(h(p)-p)*v; r = p+(q-p)*w
    return (p, q, r)
def masses(P):
    # atom P1 = E2 cap E3 (= r), P2 = E1 cap E3 (= q), P3 = E1 cap E2 (= p); Q_i = 1 - two others
    a = [P[2], P[1], P[0]]
    return a+[1-a[1]-a[2], 1-a[0]-a[2], 1-a[0]-a[1]]
def light(P): return max(P) <= t/2
def Kidx(P, i, which):
    x = P[i]; s = sum(P)-x
    if which == 1: return x+s <= t and 2*x <= 3*t-1 and 3*s <= 3*t-1
    return s <= t <= x+s and 2*x <= 3*t-1 and 4*x+3*s <= 7*t-2 and 2*x+3*s <= 4*t-1
def lp_check(m, pat):
    """pat: list per atom of allowed masks. exact check that loads <= t is achievable. returns True/False"""
    sv = pywraplp.Solver.CreateSolver('GLOP')
    z = sv.NumVar(0, 10, 'z'); X = {}
    for a in range(6):
        ms = pat[a]
        if not ms:
            if m[a] > 0 and any(m[e[1] if e[0] == a else e[0]] > 0 for e in E6 if a in e): return False
            continue
        for S in ms: X[a, S] = sv.NumVar(0, 10, '')
        sv.Add(sum(X[a, S] for S in ms) == float(m[a]))
    for j in range(6):
        sv.Add(sum(X[a, S] for (a, S) in X if S >> j & 1) <= z)
    sv.Minimize(z)
    if sv.Solve() != pywraplp.Solver.OPTIMAL: return False
    if z.solution_value() > float(t)-1e-7: return False
    # exact repair: per atom, rescale the clipped float solution to sum exactly to m[a]
    load = [Fr(0)]*6
    for a in range(6):
        ms = pat[a]
        if not ms: continue
        vals = {S: Fr(max(0.0, X[a, S].solution_value())) for S in ms}
        tot = sum(vals.values())
        if m[a] == 0: continue
        if tot == 0: return False
        for S in ms:
            y = vals[S]*m[a]/tot
            for j in range(6):
                if S >> j & 1: load[j] += y
    return max(load) <= t
def valid_pattern(pat):
    for (u, v) in E6:
        for S in pat[u]:
            for T in pat[v]:
                if not S & T: return False
    return True
LIBF = 'cert7_lib.pkl'
LIB = pickle.load(open(LIBF, 'rb')) if os.path.exists(LIBF) else []
def find_pattern(Pc):
    m = [float(x) for x in masses(Pc)]
    v, pat, opt = ex4.solve(m, E6, 6, N=600, tl=tl, target=float(t)-0.002)
    if v is None: return None
    P = [tuple(sorted(S for S, x in pat.get(a, []))) for a in range(6)]
    # atoms dropped by ex4 (zero mass) get no masks
    if not valid_pattern(P): return None
    return P
stats = {'light': 0, 'K': 0, 'static': 0, 'left': 0}
left = []
def cell(c, d):
    (u0, u1), (v0, v1), (w0, w1) = c
    corners = [image(u, v, w) for u in (u0, u1) for v in (v0, v1) for w in (w0, w1)]
    if all(light(P) for P in corners): stats['light'] += 1; return
    for i in range(3):
        for wh in (1, 2):
            if all(Kidx(P, i, wh) for P in corners): stats['K'] += 1; return
    Ms = [masses(P) for P in corners]
    for pat in LIB:
        if all(lp_check(m, pat) for m in Ms): stats['static'] += 1; return
    Pc = image((u0+u1)/2, (v0+v1)/2, (w0+w1)/2)
    pat = find_pattern(Pc)
    if pat is not None and all(lp_check(m, pat) for m in Ms):
        LIB.insert(0, pat); stats['static'] += 1; return
    if d >= depth:
        stats['left'] += 1; left.append((c, [tuple(round(float(x), 4) for x in P) for P in corners[::7]])); return
    # bisect the longest side (in parameter space)
    L = [u1-u0, v1-v0, w1-w0]; k = L.index(max(L))
    for half in range(2):
        cc = list(c); a, b = c[k]; mid = (a+b)/2
        cc[k] = (a, mid) if half == 0 else (mid, b)
        cell(tuple(cc), d+1)
T0 = time.time()
g = [Fr(i, n) for i in range(n+1)]
for i in range(n):
    for j in range(n):
        for l in range(n):
            cell(((g[i], g[i+1]), (g[j], g[j+1]), (g[l], g[l+1])), 0)
    print('..', i, stats, round(time.time()-T0), flush=True)
    pickle.dump(LIB, open(LIBF, 'wb'))
print('DONE', piece, 't =', t, stats, 'lib', len(LIB), round(time.time()-T0))
for c, pp in left: print('LEFT', [(float(a), float(b)) for a, b in c], pp)
