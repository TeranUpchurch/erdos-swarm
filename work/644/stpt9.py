# static six-row value at given profiles: minimise the max load (CP-SAT, k=N), patterns go to stat9_pts.pkl.  usage: stpt9.py secs p,q,r ...
import sys, pickle, os
from fractions import Fraction as Fr
from ortools.sat.python import cp_model
from eng8 import minimal
import stat8
def static(z, tl, N=420, s=6, workers=3, ub=None, lb=None):
    full = (1 << s)-1; masks = range(1, full+1); M = cp_model.CpModel(); p, q, r = [float(x) for x in z]
    m = [r, q, p, 1-q-p, 1-r-p, 1-r-q]; y = {(a, S): M.NewBoolVar('') for a in range(3) for S in masks}
    tr = lambda a, T: [y[a, S] for S in masks if not S & T]
    for u, v in ((0, 1), (0, 2), (1, 2)):
        for S in masks:
            for T in masks:
                if not S & T: M.AddBoolOr([y[u, S].Not(), y[v, T].Not()])
    x = {}
    for a in range(6):
        w = int(round(m[a]*N)); b = a % 3
        for S in masks:
            x[a, S] = M.NewIntVar(0, w, '')
            if a < 3: M.Add(x[a, S] <= w*y[a, S])
            else:
                bad = tr(b, S)
                if bad:
                    g = M.NewBoolVar(''); M.Add(x[a, S] <= w*g)
                    for l in bad: M.AddImplication(g, l.Not())
        M.Add(sum(x[a, S] for S in masks) == w)
    L = M.NewIntVar(0, N, '')
    Ls = [sum(x[a, S] for a in range(6) for S in masks if S >> j & 1) for j in range(s)]
    for l in Ls: M.Add(l <= L)
    for j in range(s-1): M.Add(Ls[j] >= Ls[j+1])
    if lb: M.Add(L >= int(lb*N))
    M.Minimize(L); sv = cp_model.CpSolver(); sv.parameters.max_time_in_seconds = tl; sv.parameters.num_workers = workers
    st = sv.Solve(M)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE): return None, None
    pat = tuple(minimal([S for S in masks if sv.Value(x[a, S]) > 0]) for a in range(6))
    return sv.Value(L)/N, pat
if __name__ == '__main__':
    fn = 'stat9_pts.pkl'
    for a in sys.argv[2:]:
        z = [float(x) for x in a.split(',')]; v, pat = static(z, float(sys.argv[1])); print(a, 'static <=', v, pat, flush=True)
        L = pickle.load(open(fn, 'rb')) if os.path.exists(fn) else []
        if pat and pat not in L: L.append(pat); pickle.dump(L, open(fn, 'wb'))
