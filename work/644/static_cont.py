# Continuous version: minimal max row size L(p) (units of k) for the static s-row completion of a triple profile.
# MILP (SCIP): binary u[class,spectrum], continuous mass x.  usage: python static_cont.py s D [list a,b,c/...]  (p = a/D ...)
import sys
from ortools.linear_solver import pywraplp

EDGES = [('P1', 'P2'), ('P1', 'P3'), ('P2', 'P3'), ('P1', 'Q1'), ('P2', 'Q2'), ('P3', 'Q3')]

def minL(s, p, want=False, tl=60):
    p1, p2, p3 = p
    mass = {'P1': p1, 'P2': p2, 'P3': p3, 'Q1': 1-p2-p3, 'Q2': 1-p1-p3, 'Q3': 1-p1-p2}
    act = [c for c in mass if mass[c] > 1e-12]
    edges = [e for e in EDGES if e[0] in act and e[1] in act]
    spec = list(range(1, 1 << s))
    m = pywraplp.Solver.CreateSolver('SCIP'); m.SetTimeLimit(int(tl*1000))
    u = {}; x = {}
    for c in act:
        for S in spec:
            u[c, S] = m.BoolVar(''); x[c, S] = m.NumVar(0, mass[c], '')
            m.Add(x[c, S] <= mass[c]*u[c, S])
        m.Add(sum(x[c, S] for S in spec) == mass[c])
    for a, b in edges:
        for S in spec:
            for T in spec:
                if S & T == 0: m.Add(u[a, S]+u[b, T] <= 1)
    L = m.NumVar(0, 3, 'L')
    for j in range(s):
        m.Add(sum(x[c, S] for c in act for S in spec if S >> j & 1) <= L)
    m.Minimize(L); st = m.Solve()
    val = L.solution_value()
    if want:
        return val, [(c, [j for j in range(s) if S >> j & 1], round(x[c, S].solution_value(), 5)) for c in act for S in spec if x[c, S].solution_value() > 1e-9]
    return val, st == pywraplp.Solver.OPTIMAL

if __name__ == '__main__':
    s, D = int(sys.argv[1]), int(sys.argv[2])
    if len(sys.argv) > 3:
        for q in sys.argv[3].split('/'):
            p = tuple(int(z)/D for z in q.split(','))
            print(q, minL(s, p, want=True), flush=True)
    else:
        for a in range(D+1):
            for b in range(a+1):
                for c in range(b+1):
                    if a+b > D: continue
                    v, ok = minL(s, (a/D, b/D, c/D))
                    print(a, b, c, '%.5f' % v, '' if ok else 'NOTOPT', flush=True)
