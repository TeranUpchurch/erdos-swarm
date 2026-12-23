"""Non-threshold profile families, equal block sizes n.  P = finite list of profiles (b_1..b_d), sum 1.
nstar(P) = min n for which some r-tuple from P can be placed with NO 2-transversal (MILP).
Family valid for n < nstar.  c(P,n) = min total s such that every p has a v with s_v >= n-p_v (kill cost)."""
import sys, itertools, random, time
from ortools.linear_solver import pywraplp
def nstar(P, r=7, tl=20):
    d = len(P[0]); full = (1 << r) - 1; S = range(1, 1 << r)
    s = pywraplp.Solver.CreateSolver("SCIP"); s.SetTimeLimit(int(tl * 1000))
    z = {a: s.BoolVar("") for a in S}
    y = [[s.BoolVar("") for _ in P] for _ in range(r)]
    n = s.NumVar(0, 4, "n")
    w = [{a: s.NumVar(0, 4, "") for a in S} for _ in range(d)]
    for a in S:
        for v in range(d): s.Add(w[v][a] <= 2 * z[a])
        b = full ^ a
        if a < b and b: s.Add(z[a] + z[b] <= 1)
        for i in range(r):
            if not a >> i & 1: s.Add(z[a] <= z[a | 1 << i])
    for v in range(d):
        s.Add(sum(w[v].values()) == n)
        for i in range(r):
            s.Add(sum(w[v][a] for a in S if not a >> i & 1) >= sum(y[i][j] * P[j][v] for j in range(len(P))))
    for i in range(r):
        s.Add(sum(y[i]) == 1)
        if i: s.Add(sum(j * y[i][j] for j in range(len(P))) >= sum(j * y[i - 1][j] for j in range(len(P))))
    s.Minimize(n)
    st = s.Solve()
    if st not in (0, 1): return None
    tup = [max(range(len(P)), key=lambda j: y[i][j].solution_value()) for i in range(r)]
    return n.solution_value(), s.Objective().BestBound(), st, tup
def cost(P, n):
    d = len(P[0]); best = 9
    lev = [sorted({0.0} | {n - p[v] for p in P}) for v in range(d)]
    for s in itertools.product(*lev):
        if sum(s) < best and all(any(s[v] >= n - p[v] - 1e-9 and s[v] > 1e-9 or p[v] > n for v in range(d)) for p in P): best = sum(s)
    return best
def orbit(ps): return sorted({q for p in ps for q in itertools.permutations(p)}, reverse=True)
if __name__ == "__main__":
    t0 = time.time(); seed = int(sys.argv[1]); random.seed(seed); T = float(sys.argv[2])
    fixed = {0: [[(1, 0)], [(.6, .4)], [(.7, .3)], [(.8, .2)], [(.75, .25), (.5, .5)], [(1, 0), (.5, .5)], [(.9, .1), (.6, .4)]],
             1: [[(.5, .5, 0)], [(.6, .2, .2)], [(.6, .4, 0)], [(.5, .25, .25)], [(.7, .3, 0)], [(.4, .4, .2)], [(.8, .1, .1)]]}[seed]
    for g in fixed:
        if time.time() - t0 > T: break
        P = orbit(g); t = time.time(); x = nstar(P, tl=25)
        if x is None: print(g, "no sol"); continue
        print(g, "n<=%.4f (bd %.4f)" % x[:2], "c<=%.4f" % cost(P, x[0]), "opt" if x[2] == 0 else "tl", [P[j] for j in x[3]], round(time.time() - t, 1), flush=True)
