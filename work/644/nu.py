"""nu(r) = max total weight w on an INTERSECTING family of nonempty subsets of [r]
with every i in [r] having weighted degree <= 1.   (single-block lower bound:
f(k,r) >= about k/(nu(r)-1))
MILP by CP-SAT with integer weights would lose exactness, so use MIP via SCIP/HiGHS."""
import sys, itertools
from ortools.linear_solver import pywraplp
r = int(sys.argv[1]); tl = int(sys.argv[2])
s = pywraplp.Solver.CreateSolver("SCIP")
# minimal sets suffice up to size: a set of size m has weight <=1
full = (1 << r) - 1
S = range(1, 1 << r)
w = {a: s.NumVar(0, 1, "") for a in S}
z = {a: s.BoolVar("") for a in S}
for a in S:
    s.Add(w[a] <= z[a])
    b = full ^ a
    if a < b and b: s.Add(z[a] + z[b] <= 1)
# maximal intersecting families are up-closed: z monotone + complement => intersecting
for a in S:
    for i in range(r):
        if not a >> i & 1: s.Add(z[a] <= z[a | 1 << i])
for i in range(r): s.Add(sum(w[a] for a in S if a >> i & 1) <= 1)
s.Maximize(sum(w.values()))
s.SetTimeLimit(tl * 1000)
st = s.Solve()
print(r, "status", st, "val", s.Objective().Value(), "bound", s.Objective().BestBound())
for a in S:
    if w[a].solution_value() > 1e-6: print([i for i in range(r) if a >> i & 1], round(w[a].solution_value(), 4))
