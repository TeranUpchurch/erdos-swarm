# Round 10: pattern farm for a lemma of r10b.py at given states (main board): local search restarts vs CP-SAT (minimise max load).
# usage: farm.py tnum tden dlnum dlden lemma lsecs csecs KEY=val.. -- z1,z2,...  [z ...]      patterns are stored in libm_<lemma><TY>.pkl
import sys, time, pickle, random
from ortools.sat.python import cp_model
import r10b
from r10b import *
import lib as LB
def cps(m, E, closers, s, tl, N=300, ub=None, workers=3):
    full = (1 << s)-1; masks = range(1, full+1); M = cp_model.CpModel(); A = len(m); hub = [a for a in range(A) if a not in closers]
    y = {(a, S): M.NewBoolVar('') for a in hub for S in masks}
    for u, v in E:
        if u in hub and v in hub:
            for S in masks:
                for T in masks:
                    if not S & T: M.AddBoolOr([y[u, S].Not(), y[v, T].Not()])
    x = {}; nb = {a: [v if u == a else u for u, v in E if a in (u, v)] for a in range(A)}
    for a in range(A):
        w = int(round(m[a]*N))
        for S in masks:
            x[a, S] = M.NewIntVar(0, w, '')
            if a in hub: M.Add(x[a, S] <= w*y[a, S])
            else:
                g = M.NewBoolVar(''); M.Add(x[a, S] <= w*g)
                for b in nb[a]:
                    for T in masks:
                        if not S & T: M.AddImplication(g, y[b, T].Not())
        M.Add(sum(x[a, S] for S in masks) == w)
    L = M.NewIntVar(0, N, ''); Ls = [sum(x[a, S] for a in range(A) for S in masks if S >> j & 1) for j in range(s)]
    for l in Ls: M.Add(l <= L)
    for j in range(s-1): M.Add(Ls[j] >= Ls[j+1])
    M.Minimize(L); sv = cp_model.CpSolver(); sv.parameters.max_time_in_seconds = tl; sv.parameters.num_workers = workers
    st = sv.Solve(M)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE): return 9, None, 0
    return sv.Value(L)/N, [minimal([S for S in masks if sv.Value(x[a, S]) > 0]) for a in range(A)], sv.BestObjectiveBound()/N
if __name__ == '__main__':
    a = sys.argv; t = Fr(int(a[1]), int(a[2])); dl = Fr(int(a[3]), int(a[4])); name = a[5]; ls, cs = float(a[6]), float(a[7]); i = a.index('--')
    for x in a[8:i]: k, v = x.split('='); OPT[k] = v
    P, B, lins = spec(name, t, dl); M = Multi(B, name+OPT.get('TY', '')); b = B[0]; print(name, 'lib', len(M.lib))
    for zs in a[i+1:]:
        z = [Fr(x).limit_denominator(10**5) for x in zs.split(',')]; m = [max(0., float(v)) for v in b.m(z)]; print(zs, [round(x, 3) for x in m], flush=True)
        L = LB.Lib(len(m), b.E, 5); L.rng.seed(time.time_ns())
        for p in b.lib: L.key.add(tuple(sum(1 << S for S in ms) for ms in p)); L.pats.append(tuple(sum(1 << S for S in ms) for ms in p))
        L.reset(); v, bi, _ = L.query(m, 0.5, 1, search=False); T0 = time.time(); out = [round(v, 4)]
        while time.time()-T0 < ls:
            v = min((L.query(m, 0.5, 0.01, search=False)[0]), 9); L2 = LB.Lib(len(m), b.E, 5); L2.rng.seed(time.time_ns()); w, bj, _ = L2.query(m, 0.5, 4); out.append(round(w, 4))
            if w <= float(t)+0.002: b.add([minimal([S for S in range(1, 32) if L2.pats[bj][q] >> S & 1]) for q in range(len(m))])
        print('  lib / restarts', out, flush=True)
        if cs:
            w, pat, lb = cps(m, b.E, b.closers, 5, cs); print('  cpsat', round(w, 4), 'lb', round(lb, 4), flush=True)
            if pat and w <= float(t)+0.002: b.add(pat)
        M.sync(); M.save()
