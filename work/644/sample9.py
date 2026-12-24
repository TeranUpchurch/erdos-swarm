# Referee audit (between rounds 9 and 10). Usage: python sample9.py  (needs verify9.py and cert9_*_701_1000.pkl here)
# Random-point audit: every sampled point of each root lies in some leaf, and that leaf's test holds AT the point.
import sys, pickle, random
sys.argv = [sys.argv[0], '701', '1000']
import verify9 as V
import numpy as np
from scipy.optimize import linprog
random.seed(1); t = float(V.t)
def lp_load(pat, E, m, s):
    act = [a for a in range(len(m)) if m[a] > 1e-12]
    var = [(a, S) for a in act for S in pat[a]]; nv = len(var)+1
    A_ub = [[1.0 if (S >> j) & 1 else 0.0 for a, S in var]+[-1.0] for j in range(s)]
    A_eq = [[1.0 if aa == a else 0.0 for aa, S in var]+[0.0] for a in act]
    r = linprog([0]*(nv-1)+[1], A_ub=A_ub, b_ub=[0.0]*s, A_eq=A_eq, b_eq=[m[a] for a in act], bounds=[(0, None)]*nv, method='highs')
    return r.fun if r.status == 0 else 9
def fev(c, z): return float(c[0])+sum(float(a)*x for a, x in zip(c[1:], z))
for part in ('prof_B', 'prof_LL', 'prof_LH', 'prof_HH', 'M1', 'N1', 'N2'):
    D = pickle.load(open('cert9_%s_701_1000.pkl' % part, 'rb'))
    if part.startswith('prof_'): root = V.prof_root(part[5:]); n = 3; E, mass, s = V.E6, V.mass6, 6
    else: root = V.rep_root(part); n, E, mass, s = V.REP[part]
    Vs = V.vertices(root, n); lo = [min(float(v[i]) for v in Vs) for i in range(n)]; hi = [max(float(v[i]) for v in Vs) for i in range(n)]
    got = 0; worst = 0; tries = 0
    while got < 1500 and tries < 300000:
        tries += 1; z = [random.uniform(lo[i], hi[i]) for i in range(n)]
        if not all(fev(c, z) >= 0 for c in root): continue
        got += 1
        hits = [test for path, test in D['leaves'] if all(fev(c, z) >= -1e-12 for c in path)]
        assert hits, ('uncovered point', part, z)
        ok = False
        for test in hits:
            if isinstance(test, str): ok = ok or all(fev(f, z) >= -1e-12 for f in V.LIN[test])
            else:
                L = lp_load(test, E, [float(x) for x in mass(tuple(z))], s); worst = max(worst, L if L < 9 else 0); ok = ok or L <= t + 1e-9
        assert ok, ('test fails at interior point', part, z)
    print(part, 'sampled', got, 'points OK; worst pattern load', round(worst, 5))
