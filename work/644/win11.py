# Round 11: decision version of score11: does the named request win the profile at t?  CP-SAT gets cp seconds per hard state (floor t-0.008).
# usage: python win11.py t dl secs cp names(comma) p,q,r ...     names: a comma list of names of named11, or 'all'
import sys, time, random
from score11 import *
from ortools.sat.python import cp_model
def cpd(m, E, hub, n, s, tl, t, N=500, workers=3, floor=0.008):
    """pattern with max load <= t (N-grid), minimised down to t-floor; returns (value, pat) or (None, proved)"""
    full = (1 << s)-1; masks = range(1, full+1); M = cp_model.CpModel(); hs = set(hub)
    y = {(a, S): M.NewBoolVar('') for a in hub for S in masks}
    for u, v in E:
        if u in hs and v in hs:
            for S in masks:
                for T in masks:
                    if not S & T: M.AddBoolOr([y[u, S].Not(), y[v, T].Not()])
    x = {}; nb = {a: [v if u == a else u for u, v in E if a in (u, v)] for a in range(n)}
    for a in range(n):
        w = int(round(m[a]*N))
        for S in masks:
            x[a, S] = M.NewIntVar(0, w, '')
            if a in hs: M.Add(x[a, S] <= w*y[a, S])
            elif w:
                g = M.NewBoolVar(''); M.Add(x[a, S] <= w*g)
                for b in nb[a]:
                    for T in masks:
                        if not S & T: M.AddImplication(g, y[b, T].Not())
        M.Add(sum(x[a, S] for S in masks) == w)
    L = M.NewIntVar(int((t-floor)*N), int(t*N+0.6), ''); Ls = [sum(x[a, S] for a in range(n) for S in masks if S >> j & 1) for j in range(s)]
    for l in Ls: M.Add(l <= L)
    for j in range(s-1): M.Add(Ls[j] >= Ls[j+1])
    M.Minimize(L); sv = cp_model.CpSolver(); sv.parameters.max_time_in_seconds = tl; sv.parameters.num_workers = workers
    st = sv.Solve(M)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE): return None, st == cp_model.INFEASIBLE
    return sv.Value(L)/N, [minimal([S for S in masks if sv.Value(x[a, S]) > 0]) for a in range(n)]
def val2(e, m, trs, cut, cp):
    v = min([e.triple(a) for a in trs]+[9])
    if v <= cut: return v
    v = min(v, e.M.query(m, cut, 0, search=False)[0])
    if v <= cut: return v
    w, pat = cpd(m, E12, range(6), 12, 5, cp, e.t); e.ncp += 1
    if w is None: e.proved = pat; return v
    fam = tup([list(p) if p else [31] for p in pat])
    # atoms of zero mass: give them every mask compatible with their neighbours
    if fam not in e.M.key: e.M.store(list(fam), np.ones(5)/5, None, 0); e.new.append(fam)
    return min(v, w if w <= e.t else 9, e.M.query(m, cut, 0, search=False)[0])
Ev11.val = val2
def decide(e, prof, names, secs, cp, rng, verbose=True, casef=cases10):
    N = named11(e.T, prof); T0 = time.time(); out = []
    for nm in (list(N) if names == ['all'] else names):
        if nm not in N: continue
        if time.time()-T0 > secs: out.append((nm, 'TIME')); break
        c0 = e.ncp; e.proved = None; w, info, n = score(e, prof, N[nm], e.t+0.0005, cp, rng, casef=casef); ok = w <= e.t+0.0005
        out.append((nm, 'WIN' if ok else 'lose %.4f' % w, n, e.ncp-c0, '' if ok else 'proved' if e.proved else 'timeout'))
        if ok: break
    print([round(float(x), 4) for x in prof], out, round(time.time()-T0), 's', flush=True); e.save(); return out
if __name__ == '__main__':
    t = Fr(sys.argv[1]); e = Ev11(t, Fr(sys.argv[2])); print('t', float(t), 'libs', len(e.M.pats), len(e.S.pats), flush=True)
    for a in sys.argv[6:]: decide(e, tuple(F(x) for x in a.split(',')), sys.argv[5].split(','), float(sys.argv[3]), float(sys.argv[4]), random.Random(1))
