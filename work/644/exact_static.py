# Exact static check for a triple profile (Problem 644, three anchors E1,E2,E3 with empty common intersection).
# Classes P1,P2,P3 (P_i = E_j cap E_l), Q1,Q2,Q3 (Q_i = private part of E_i). Bad pairs: P_i-P_j, P_i-Q_i.
# s rows (sets of size <= t); every bad pair must lie in a common row. Integer masses, exact via CP-SAT.
# usage: python exact_static.py k t s p1,p2,p3[/...]      (all integers, k = edge size)
import sys, itertools
from ortools.sat.python import cp_model

def solve(k, t, s, p, tl=60.0, want=False):
    p1, p2, p3 = p
    mass = {'P1': p1, 'P2': p2, 'P3': p3, 'Q1': k-p2-p3, 'Q2': k-p1-p3, 'Q3': k-p1-p2}
    if min(mass.values()) < 0: return None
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
    for j in range(s):
        m.Add(sum(x[c, S] for c in act for S in spec if S >> j & 1) <= t)
    # symmetry breaking: row loads nonincreasing is not valid with <= t only; skip
    sol = cp_model.CpSolver(); sol.parameters.max_time_in_seconds = tl; sol.parameters.num_workers = 2
    st = sol.Solve(m)
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        if want:
            return True, [(c, [j for j in range(s) if S >> j & 1], sol.Value(x[c, S])) for c in act for S in spec if sol.Value(x[c, S]) > 0]
        return True
    if st == cp_model.INFEASIBLE: return False
    return None

if __name__ == '__main__':
    k, t, s = map(int, sys.argv[1:4])
    for q in sys.argv[4].split('/'):
        p = tuple(map(int, q.split(',')))
        print(p, solve(k, t, s, p, want=True), flush=True)
