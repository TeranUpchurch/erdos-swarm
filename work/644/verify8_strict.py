# Referee re-check of cert8 (see REFEREE_r8.md). Usage: python verify8_strict.py . cert8_prof_B.pkl ... (the first argument is the folder holding verify8.py)
# Strict re-check of cert8: every atom with positive mass must be split (no "act" shortcut), masses must be >= 0,
# tests must match their piece, and vertex dedupe uses exact values.
import sys, pickle, itertools
sys.path.insert(0, sys.argv[1])
import numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
_argv = sys.argv; sys.argv = sys.argv[:1]
import verify8 as V
sys.argv = _argv
t = V.t
ALLOWED = {'prof_B': {'adB', 'adBx', 'K1p', 'K1q', 'K1r', 'K2p', 'K2q', 'K2r'}, 'prof_LH': {'adC', 'adC2', 'adCx', 'K1p', 'K1q', 'K1r', 'K2p', 'K2q', 'K2r'},
           'prof_LL': {'K1p', 'K1q', 'K1r', 'K2p', 'K2q', 'K2r'}, 'prof_HH': {'K1p', 'K1q', 'K1r', 'K2p', 'K2q', 'K2r'}}
def vertices(C, n):
    A = np.array([[float(x) for x in c[1:]] for c in C]); b0 = np.array([float(c[0]) for c in C]); out = set()
    for S in itertools.combinations(range(len(C)), n):
        M = A[list(S)]
        if abs(np.linalg.det(M)) < 1e-12: continue
        z = np.linalg.solve(M, -b0[list(S)])
        if np.all(A @ z + b0 >= -1e-7):
            ze = V.gauss([[c[j+1] for j in range(n)] for c in (C[i] for i in S)], [-C[i][0] for i in S])
            if all(V.ev(c, ze) >= 0 for c in C): out.add(tuple(ze))
    return sorted(out)
def strict(pat, E, m, s, need):
    assert all(x >= 0 for x in m), ('negative mass', m)
    for u, v in E:
        assert all(S & T for S in pat[u] for T in pat[v])
    act = [a for a in range(len(m)) if a in need and m[a] > 0]
    var = [(a, S) for a in act for S in pat[a]]; nv = len(var) + 1
    A_ub = [[1.0 if (S >> j) & 1 else 0.0 for a, S in var] + [-1.0] for j in range(s)]
    A_eq = [[1.0 if aa == a else 0.0 for aa, S in var] + [0.0] for a in act]
    res = linprog([0]*(nv-1)+[1], A_ub=A_ub, b_ub=[0.0]*s, A_eq=A_eq, b_eq=[float(m[a]) for a in act], bounds=[(0, None)]*nv, method='highs')
    if res.status != 0: return None
    load = [Fr(0)]*s
    for a in act:
        vals = {S: Fr(res.x[i]).limit_denominator(10**9) for i, (aa, S) in enumerate(var) if aa == a}
        vals = {S: x for S, x in vals.items() if x > 0}; tot = sum(vals.values())
        if tot == 0: return None
        for S, x in vals.items():
            for j in range(s):
                if (S >> j) & 1: load[j] += x*m[a]/tot
    return max(load)
bad = 0
for fn in sys.argv[2:]:
    D = pickle.load(open(fn, 'rb')); name = D['name']
    if name.startswith('prof_'): root = V.prof_root(name[5:]); n = 3; E, mass, s = V.E6, V.mass6, 6
    else: root = V.rep_root(*D['extra']); n = 5; E, mass, s = V.E5, V.mass5, 5
    worst = Fr(0); nvx = 0; dropped = 0
    for path, test in D['leaves']:
        Vs = vertices(root + list(path), n); nvx += len(Vs)
        if isinstance(test, str):
            assert test in ALLOWED[name], ('test not allowed here', name, test)
            for v in Vs: assert all(V.ev(f, v) >= 0 for f in V.LIN[test])
        else:
            pos = {a for a in range(len(mass(Vs[0]))) if any(mass(v)[a] > 0 for v in Vs)}
            need = {a for a in pos if any(w in pos for u, v2 in E for w in (u, v2) if a in (u, v2) and w != a)}
            for v in Vs:
                m = mass(v)
                act_old = [a for a in range(len(m)) if m[a] > 0 and any(m[w] > 0 for u, v2 in E for w in (u, v2) if a in (u, v2) and w != a)]
                dropped += sum(1 for a in range(len(m)) if m[a] > 0 and a not in act_old)
                L = strict(test, E, m, s, need)
                if L is None or L > t: bad += 1; print('FAIL', fn, [float(x) for x in v], L and float(L))
                else: worst = max(worst, L)
    print(fn, 'leaves', len(D['leaves']), 'vertices', nvx, 'atoms the old check skipped', dropped, 'worst load', float(worst))
print('STRICT FAILURES', bad)
