# Exact (up to integer scaling N) min-max-load static cover by CP-SAT.
# atoms with masses mm, bad pairs E (atom pairs), s rows. Each atom's mass is split over masks (subsets of rows);
# for a bad pair (u,v) every used mask of u meets every used mask of v.
from ortools.sat.python import cp_model
def solve(mm, E, s, N=600, tl=10.0, target=None, hint=None):
    E = [(u, v) for u, v in E if mm[u] > 1e-9 and mm[v] > 1e-9]
    act = sorted({x for e in E for x in e})
    if not act: return 0.0, {}, True
    full = (1 << s)-1; masks = list(range(1, full+1))
    M = cp_model.CpModel()
    W = {u: int(round(mm[u]*N)) for u in act}
    y = {(u, S): M.NewBoolVar('') for u in act for S in masks}
    x = {(u, S): M.NewIntVar(0, W[u], '') for u in act for S in masks}
    for u in act:
        M.Add(sum(x[u, S] for S in masks) == W[u])
        for S in masks: M.Add(x[u, S] <= W[u]*y[u, S])
    nb = {u: set() for u in act}
    for u, v in E: nb[u].add(v); nb[v].add(u)
    for u, v in E:
        for S in masks:
            for T in masks:
                if not S & T: M.AddBoolOr([y[u, S].Not(), y[v, T].Not()])
    # symmetry breaking light: none
    z = M.NewIntVar(0, 3*N, '')
    for j in range(s):
        M.Add(sum(x[u, S] for u in act for S in masks if S >> j & 1) <= z)
    if target is not None:
        M.Add(z <= int(target*N));
    M.Minimize(z)
    sv = cp_model.CpSolver(); sv.parameters.max_time_in_seconds = tl; sv.parameters.num_workers = 1
    st = sv.Solve(M)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE): return None, None, st == cp_model.INFEASIBLE
    pat = {u: [(S, sv.Value(x[u, S])/N) for S in masks if sv.Value(x[u, S]) > 0] for u in act}
    return sv.Value(z)/N, pat, st == cp_model.OPTIMAL
