# Random replier on the disjoint board (E1, E2 disjoint, both of mass K; m moves of named mass 1; reply total K).
# rho = (K-1)/(2K-1).  Histories of E1-points must cross-intersect histories of E2-points.
# LP: max K' s.t. loads <= 1, for fixed rho and fixed cross-intersecting maximal pair (A, B=dual A).  Player beats it iff K' >= K.
# usage: python randboard.py m K seconds seed
import sys, time, random
from ortools.linear_solver import pywraplp
m = int(sys.argv[1]); K = float(sys.argv[2]); LIM = float(sys.argv[3]); seed = int(sys.argv[4])
rho = (K - 1) / (2 * K - 1); N = 1 << m; full = N - 1
def solve(A):
    s = pywraplp.Solver.CreateSolver('GLOP'); inf = s.infinity(); U = s.NumVar(0, inf, 'K')
    load = [s.Constraint(-inf, 1.0) for _ in range(m)]; out = []
    for side in (0, 1):
        ok = (lambda h: A[h]) if side == 0 else (lambda h: not A[full ^ h])
        cur = {0: U}
        for i in range(m):
            rest = full ^ ((1 << (i + 1)) - 1); nxt = {}
            for h, x in cur.items():
                h1 = h | 1 << i; a = s.NumVar(0, inf, ''); v = s.NumVar(0, inf, '')
                c = s.Constraint(0, 0); c.SetCoefficient(x, -1); c.SetCoefficient(a, 1); c.SetCoefficient(v, 1)
                load[i].SetCoefficient(a, 1)
                y = s.NumVar(0, inf, ''); c = s.Constraint(0, 0); c.SetCoefficient(y, -1); c.SetCoefficient(a, 1); c.SetCoefficient(v, rho); nxt[h1] = y
                if ok(h | rest):
                    z = s.NumVar(0, inf, ''); c = s.Constraint(0, 0); c.SetCoefficient(z, -1); c.SetCoefficient(v, 1 - rho); nxt[h] = z
                else: v.SetUb(0)
            cur = nxt
        for h, x in cur.items():
            if not ok(h): x.SetUb(0)
        out.append(cur)
    s.Maximize(U)
    if s.Solve() != 0: return None
    return U.solution_value(), [{h: x.solution_value() for h, x in o.items()} for o in out]
rnd = random.Random(seed); t0 = time.time(); gbest = 0; bit = [1 << i for i in range(m)]; runs = 0
def flips(A):
    # minimal members of A (can move to B), minimal members of B (complement can move to A)
    r = []
    for h in range(N):
        if A[h]:
            if all(not h & b or not A[h ^ b] for b in bit): r.append(h)
        elif all(h & b or A[h | b] for b in bit): r.append(h)
    return r
while time.time() - t0 < LIM:
    w = [rnd.random() ** 1.5 for _ in range(m)]; th = sum(w) * rnd.uniform(.35, .65)
    A = [sum(w[i] for i in range(m) if h >> i & 1) >= th for h in range(N)]
    cur = solve(A); runs += 1; stall = 0
    if cur is None: continue
    while stall < 60 and time.time() - t0 < LIM:
        fin = cur[1]; B = A[:]; c = rnd.choice([1, 1, 2, 4, 8])
        for _ in range(c):
            f = flips(B)
            z = [h for h in f if (fin[0].get(h, 0) if B[h] else fin[1].get(full ^ h, 0)) < 1e-9] or f
            h = rnd.choice(z); B[h] = not B[h]
        r = solve(B)
        if r and r[0] >= cur[0] - 1e-9:
            stall = 0 if r[0] > cur[0] + 1e-7 else stall + 1; cur = r; A = B
        else: stall += 1
    if cur[0] > gbest:
        gbest = cur[0]; print('m', m, 'K', K, 'best', round(gbest, 5), 'WIN' if gbest >= K else '', '%.0fs' % (time.time() - t0), flush=True)
print('runs', runs)
