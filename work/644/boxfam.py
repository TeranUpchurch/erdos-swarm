# Box families on d blocks (scaled k=1): vertex blocks of size n_j, edges = k-sets with block profile e, a_j <= e_j <= b_j.
# tau = min cover cost (LP over which constraint kills, exact for boxes by enumeration below).
# (r,2) fails iff MILP finds intersecting H on [r] with block weights w_j(h) realising r profiles in the box.
# usage: python boxfam.py r d seconds seed
import sys, time, random, itertools
from ortools.linear_solver import pywraplp
r, d, LIM, seed = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4])
rnd = random.Random(seed); N = 1 << r
sets = list(range(1, N)); dis = [(h, g) for h in sets for g in sets if h < g and h & g == 0]
def bad(n, a, b, tl=60):
    s = pywraplp.Solver.CreateSolver('SCIP'); s.SetTimeLimit(tl * 1000); inf = s.infinity()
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
    # symmetry: edge 0 lexicographically... (none)
    st = s.Solve()
    if st in (0, 1): return True
    if st == 2: return False
    return None
def tau(n, a, b):
    # cover s: no e with a<=e<=min(b, n-s), sum e = 1.  Kill options: some block below a_j (cost n_j-a_j+), or
    # sum_j min(b_j, n_j - s_j) < 1 with s_j <= n_j - a_j.  Second: choose set J of blocks to cut, others give min(b_j,n_j).
    best = min(n[j] - a[j] for j in range(d))
    for J in itertools.product([0, 1], repeat=d):
        free = sum(min(b[j], n[j]) for j in range(d) if not J[j])
        need = 1 - free  # cut blocks must sum below need, each >= a_j
        if need <= 0: continue
        cutmin = sum(a[j] for j in range(d) if J[j])
        if cutmin >= need: continue
        # cut block j to u_j in [a_j, min(b_j,n_j)], sum u < need; cost sum n_j - u_j  -> maximise sum u = need
        cost = sum(n[j] for j in range(d) if J[j]) - need
        best = min(best, cost)
    return best
t0 = time.time(); best = 0
while time.time() - t0 < LIM:
    n = [rnd.choice([0.25, 0.5, 0.75, 1.0, 1.25, 1.5]) * rnd.random() * 2 for _ in range(d)]
    n = [round(x * 12) / 12 for x in n]
    if sum(n) < 1.5 or min(n) <= 0: continue
    a = [round(rnd.random() * x * 12 * rnd.choice([0, 1])) / 12 for x in n]
    b = [min(x, max(a[j], round(rnd.random() * 12 * 1.2) / 12)) for j, x in enumerate(n)]
    if sum(a) > 1 or sum(b) < 1: continue
    t = tau(n, a, b)
    if t <= best: continue
    res = bad(n, a, b, 30)
    if res is False:
        best = t; print('r', r, 'tau %.4f' % t, 'n', n, 'a', a, 'b', b, '%.0fs' % (time.time() - t0), flush=True)
print('done best', best)
