import itertools
from ortools.linear_solver import pywraplp
r = d = None; sets = dis = None
def setup(r_, d_):
    global r, d, sets, dis
    r, d = r_, d_; N = 1 << r; sets = list(range(1, N))
    dis = [(h, g) for h in sets for g in sets if h < g and h & g == 0]
def bad(n, a, b, tl=60):
    """True if some r profiles in the box have complements covering all pairs (no 2-cover); False if none."""
    s = pywraplp.Solver.CreateSolver('SCIP'); s.SetTimeLimit(int(tl * 1000))
    x = {h: s.BoolVar('') for h in sets}
    for h, g in dis: s.Add(x[h] + x[g] <= 1)
    w = {(j, h): s.NumVar(0, n[j], '') for j in range(d) for h in sets}
    for j in range(d):
        s.Add(sum(w[j, h] for h in sets) == n[j])
        for h in sets: s.Add(w[j, h] <= n[j] * x[h])
    for i in range(r):
        e = [n[j] - sum(w[j, h] for h in sets if h >> i & 1) for j in range(d)]
        for j in range(d): s.Add(e[j] >= a[j]); s.Add(e[j] <= b[j])
        s.Add(sum(e) == 1)
    st = s.Solve()
    if st in (0, 1): return True
    if st == 2: return False
    return None
def tau(n, a, b):
    best = min(n[j] - a[j] for j in range(d))
    for J in itertools.product([0, 1], repeat=d):
        free = sum(min(b[j], n[j]) for j in range(d) if not J[j])
        need = 1 - free
        if need <= 0: continue
        if sum(a[j] for j in range(d) if J[j]) >= need: continue
        best = min(best, sum(n[j] for j in range(d) if J[j]) - need)
    return best
