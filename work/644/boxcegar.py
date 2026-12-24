# CEGAR hill-climb over box families: maximise tau subject to (r,2).
# Pool of intersecting supports H (from MILP counterexamples); candidate passes cheap LP test against pool, then full MILP.
# usage: python boxcegar.py r d seconds seed grid
import sys, time, random
from ortools.linear_solver import pywraplp
import boxfam_core as bc
r, d, LIM, seed, G = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
rnd = random.Random(seed); bc.setup(r, d); t0 = time.time()
def lp(H, n, a, b):
    s = pywraplp.Solver.CreateSolver('GLOP')
    w = {(j, h): s.NumVar(0, n[j], '') for j in range(d) for h in H}
    for j in range(d): s.Add(sum(w[j, h] for h in H) == n[j])
    for i in range(r):
        e = [n[j] - sum(w[j, h] for h in H if h >> i & 1) for j in range(d)]
        for j in range(d): s.Add(e[j] >= a[j] - 1e-9); s.Add(e[j] <= b[j] + 1e-9)
        s.Add(sum(e) <= 1 + 1e-9); s.Add(sum(e) >= 1 - 1e-9)
    return s.Solve() in (0, 1)
def milp(n, a, b, tl):
    s = pywraplp.Solver.CreateSolver('SCIP'); s.SetTimeLimit(int(tl * 1000)); sets = bc.sets
    x = {h: s.BoolVar('') for h in sets}
    for h, g in bc.dis: s.Add(x[h] + x[g] <= 1)
    w = {(j, h): s.NumVar(0, n[j], '') for j in range(d) for h in sets}
    for j in range(d):
        s.Add(sum(w[j, h] for h in sets) == n[j])
        for h in sets: s.Add(w[j, h] <= n[j] * x[h])
    for i in range(r):
        e = [n[j] - sum(w[j, h] for h in sets if h >> i & 1) for j in range(d)]
        for j in range(d): s.Add(e[j] >= a[j]); s.Add(e[j] <= b[j])
        s.Add(sum(e) == 1)
    st = s.Solve()
    if st in (0, 1): return [h for h in sets if x[h].solution_value() > .5]
    return False if st == 2 else None
pool = []
def ok(n, a, b, tl):
    for H in pool:
        if lp(H, n, a, b): return False
    res = milp(n, a, b, tl)
    if res is None: return None
    if res: pool.append(res); return False
    return True
def valid(n, a, b): return all(x > 0 for x in n) and all(0 <= a[j] <= b[j] <= n[j] for j in range(d)) and sum(a) <= 1 <= sum(b)
best = None; cur = None; tested = 0; unknown = 0
while time.time() - t0 < LIM:
    if cur is None or rnd.random() < 0.05:
        n = [rnd.randint(1, 2 * G) / G for _ in range(d)]
        a = [rnd.randint(0, int(x * G)) / G * rnd.choice([0, 1]) for x in n]
        b = [round(rnd.uniform(a[j], n[j]) * G) / G for j in range(d)]
        if not valid(n, a, b): continue
        t = bc.tau(n, a, b)
        if best and t < best[0] * 0.8: continue
    else:
        t0_, n, a, b = cur; n, a, b = n[:], a[:], b[:]
        for _ in range(rnd.choice([1, 1, 2, 3])):
            v = rnd.choice([n, a, b]); j = rnd.randrange(d); v[j] = max(0, round(v[j] * G + rnd.choice([-1, 1])) / G)
        if not valid(n, a, b): continue
        t = bc.tau(n, a, b)
        if t < t0_ - 1e-9: continue
    tested += 1; res = ok(n, a, b, 40)
    if res is None: unknown += 1; continue
    if not res: continue
    cur = (t, n, a, b)
    if best is None or t > best[0] + 1e-9:
        best = cur; print('r', r, 'tau %.4f' % t, 'n', [round(x * G) for x in n], 'a', [round(x * G) for x in a], 'b', [round(x * G) for x in b], '/%d' % G, 'pool', len(pool), '%.0fs' % (time.time() - t0), flush=True)
print('best', best and best[0], 'tested', tested, 'unknown', unknown, 'pool', len(pool))
