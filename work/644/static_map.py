# Minimal max row size L(p) for the static 6-row (or s-row) completion of a triple profile, exact by CP-SAT.
# usage: python static_map.py k s [tl]     prints p1>=p2>=p3 (integers, units 1/k) and L
import sys
from ortools.sat.python import cp_model

def minL(k, s, p, tl=30.0):
    p1, p2, p3 = p
    mass = {'P1': p1, 'P2': p2, 'P3': p3, 'Q1': k-p2-p3, 'Q2': k-p1-p3, 'Q3': k-p1-p2}
    edges = [('P1', 'P2'), ('P1', 'P3'), ('P2', 'P3'), ('P1', 'Q1'), ('P2', 'Q2'), ('P3', 'Q3')]
    act = [c for c in mass if mass[c] > 0]
    edges = [e for e in edges if mass[e[0]] > 0 and mass[e[1]] > 0]
    spec = list(range(1, 1 << s))
    m = cp_model.CpModel(); u = {}; x = {}
    for c in act:
        for S in spec:
            u[c, S] = m.NewBoolVar(''); x[c, S] = m.NewIntVar(0, mass[c], '')
            m.Add(x[c, S] <= mass[c]*u[c, S])
        m.Add(sum(x[c, S] for S in spec) == mass[c])
    for a, b in edges:
        for S in spec:
            for T in spec:
                if S & T == 0: m.AddBoolOr([u[a, S].Not(), u[b, T].Not()])
    L = m.NewIntVar(0, 3*k, 'L')
    for j in range(s):
        m.Add(sum(x[c, S] for c in act for S in spec if S >> j & 1) <= L)
    m.Minimize(L)
    sol = cp_model.CpSolver(); sol.parameters.max_time_in_seconds = tl; sol.parameters.num_workers = 2
    st = sol.Solve(m)
    return sol.Value(L), int(sol.BestObjectiveBound()), st == cp_model.OPTIMAL

if __name__ == '__main__':
    k, s = int(sys.argv[1]), int(sys.argv[2]); tl = float(sys.argv[3]) if len(sys.argv) > 3 else 30.
    D = int(sys.argv[4]) if len(sys.argv) > 4 else k; f = k//D
    for a in range(D+1):
        for b in range(a+1):
            for c in range(b+1):
                if a+b > D: continue
                L, lb, opt = minL(k, s, (a*f, b*f, c*f), tl)
                print(a, b, c, L, lb, 'opt' if opt else 'NOTOPT', '%.4f' % (L/k), flush=True)
