# Referee audit (between rounds 10 and 11). Usage: python sample10.py  (needs verify10.py and cert10f_*_139_200_21_50.pkl here)
# Random-point audit of cert10f (t=139/200, dl=21/50): sample points of every root (rejection sampling in an LP bounding box),
# find a leaf containing each, and check that leaf's test AT the point (pattern loads by LP at the point; K and linear tests directly).
import sys, pickle, random, glob
sys.argv = ['x', '139', '200', '21', '50']
import verify10 as V
import numpy as np
from scipy.optimize import linprog
random.seed(7); t = float(V.t)
def fev(c, z): return float(c[0])+sum(float(a)*x for a, x in zip(c[1:], z))
def lp_load(pat, E, m, s):
    if min(m) < -1e-12: return 9
    act = [a for a in range(len(m)) if m[a] > 1e-12]
    var = [(a, S) for a in act for S in pat[a]]; nv = len(var)+1
    A_ub = [[1.0 if (S >> j) & 1 else 0.0 for a, S in var]+[-1.0] for j in range(s)]
    A_eq = [[1.0 if aa == a else 0.0 for aa, S in var]+[0.0] for a in act]
    r = linprog([0]*(nv-1)+[1], A_ub=A_ub, b_ub=[0.0]*s, A_eq=A_eq, b_eq=[m[a] for a in act], bounds=[(0, None)]*nv, method='highs')
    return r.fun if r.status == 0 else 9
def Kf(name, sz):
    x = sz[int(name[2])]; s = sum(sz)-x
    if name[:2] == 'K1': return x+s <= t+1e-12 and 2*x <= 3*t-1+1e-12 and 3*s <= 3*t-1+1e-12
    return s <= t+1e-12 and t <= x+s+1e-12 and 2*x <= 3*t-1+1e-12 and 4*x+3*s <= 7*t-2+1e-12 and 2*x+3*s <= 4*t-1+1e-12
def bbox(C, n):
    A = [[-float(x) for x in c[1:]] for c in C]; b0 = [float(c[0]) for c in C]; lo = []; hi = []
    for i in range(n):
        e = [0.0]*n; e[i] = 1.0
        lo.append(linprog(e, A_ub=A, b_ub=b0, bounds=[(None, None)]*n, method='highs').fun)
        e[i] = -1.0; hi.append(-linprog(e, A_ub=A, b_ub=b0, bounds=[(None, None)]*n, method='highs').fun)
    return lo, hi
tot = 0
for fn in sorted(glob.glob('cert10f_*_139_200_21_50.pkl')):
    name = fn[len('cert10f_'):-len('_139_200_21_50.pkl')]; D = pickle.load(open(fn, 'rb'))
    if name.startswith('P_'):
        piece = name[2:]; root = V.prof_root(piece); n = 3; T = V.lin_tests(piece); der = None
    else:
        n, root, boards, der, pos = V.rep_root(name[2:] if name.startswith('R_') else name)
    lo, hi = bbox(root, n); got = 0; tries = 0; worst = 0
    while got < 600 and tries < 400000:
        tries += 1; z = [random.uniform(lo[i], hi[i]) for i in range(n)]
        if not all(fev(c, z) >= 0 for c in root): continue
        got += 1; ok = False
        hits = [test for path, test in D['leaves'] if all(fev(c, z) >= -1e-12 for c in path)]
        assert hits, ('uncovered', name, z)
        for test in hits:
            if name.startswith('P_'):
                if isinstance(test, str): ok = ok or all(fev(f, z) >= -1e-12 for f in T[test][0])
                else:
                    L = lp_load(test[1], V.E6, [float(x) for x in V.mass6(z[2], z[1], z[0])], 6); worst = max(worst, L if L < 9 else 0); ok = ok or L <= t+1e-9
            else:
                if isinstance(test, str): ok = ok or any(Kf(test[:2]+str(i), der(z)) for i in range(3))
                else:
                    bi, pat = (0, test) if name.startswith('R_') else test
                    E, mf, s = boards[bi]; m = mf(z) if mf else V.mass6(*der(z))
                    L = lp_load(pat, E, [float(x) for x in m], s); worst = max(worst, L if L < 9 else 0); ok = ok or L <= t+1e-9
        assert ok, ('test fails at point', name, z)
    tot += got
    print(name, 'n=%d' % n, 'sampled', got, 'of', tries, 'tries; worst load %.5f' % worst, flush=True)
print('TOTAL points', tot)
