import sys, itertools
from ortools.sat.python import cp_model

def F(n, s, tl=60):
    m = cp_model.CpModel()
    V = range(n)
    x = {e: m.NewBoolVar(str(e)) for e in itertools.combinations(V, 2)}
    t = {}
    for a, b, c in itertools.combinations(V, 3):
        v = m.NewBoolVar('t')
        es = [x[(a, b)], x[(a, c)], x[(b, c)]]
        for e in es:
            m.AddImplication(v, e)
        m.AddBoolOr([e.Not() for e in es] + [v])
        t[(a, b, c)] = v
    for (a, b) in x:
        ts = [t[tuple(sorted((a, b, c)))] for c in V if c != a and c != b]
        m.Add(sum(ts) >= 1).OnlyEnforceIf(x[(a, b)])
        m.Add(sum(ts) <= s)
    # symmetry break: vertex 0 has max degree
    deg = [sum(x[tuple(sorted((i, j)))] for j in V if j != i) for i in V]
    for i in range(1, n):
        m.Add(deg[0] >= deg[i])
    m.Maximize(sum(x.values()))
    sol = cp_model.CpSolver()
    sol.parameters.max_time_in_seconds = tl
    sol.parameters.num_workers = 2
    r = sol.Solve(m)
    edges = [e for e in x if sol.Value(x[e])]
    return int(sol.ObjectiveValue()), sol.StatusName(r), int(sol.BestObjectiveBound()), edges

if __name__ == '__main__':
    N = int(sys.argv[1]); S = [int(a) for a in sys.argv[2].split(',')]
    tl = float(sys.argv[3]) if len(sys.argv) > 3 else 60
    for n in range(3, N + 1):
        row = []
        for s in S:
            v, st, b, ed = F(n, s, tl)
            row.append((s, v, st, b))
        print(n, row, flush=True)
