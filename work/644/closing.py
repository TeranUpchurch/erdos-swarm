# Closing step of Theorem G with ARBITRARY A: worst 4-row static value over Venn configs of B1..B4 (pairwise >= b, no common point)
# and A distant from all (|A cap B_i| <= d). Heuristic max (random LP vertices + hill climb). usage: python closing.py b t secs
import sys, random, time, itertools
from ortools.linear_solver import pywraplp
from cov import static
b, t, secs = float(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3]); d = 2-t-2*b
ATOMS = [s for s in range(1, 15)]          # subsets of {0..3} as bitmasks, excluding 15 (common point)
def mem(s, i): return s >> i & 1
def rand_cfg(rng):
    sv = pywraplp.Solver.CreateSolver('GLOP')
    v = {s: sv.NumVar(0, 1, '') for s in ATOMS}; a = {s: sv.NumVar(0, 1, '') for s in ATOMS}
    for s in ATOMS: sv.Add(a[s] <= v[s])
    for i in range(4):
        sv.Add(sum(v[s] for s in ATOMS if mem(s, i)) == 1)
        sv.Add(sum(a[s] for s in ATOMS if mem(s, i)) <= d)
        for j in range(i+1, 4): sv.Add(sum(v[s] for s in ATOMS if mem(s, i) and mem(s, j)) >= b)
    sv.Add(sum(a[s] for s in ATOMS) <= 1)
    o = sv.Objective()
    for s in ATOMS: o.SetCoefficient(v[s], rng.uniform(-1, 1)); o.SetCoefficient(a[s], rng.uniform(-1, 1)+rng.choice([0, 0, 2]))
    o.SetMaximization(); assert sv.Solve() == 0
    return [v[s].solution_value() for s in ATOMS], [a[s].solution_value() for s in ATOMS]
def graph(V, A):
    n = len(ATOMS); m = A+[x-y for x, y in zip(V, A)]; E = []
    for i, s in enumerate(ATOMS):
        for j, u in enumerate(ATOMS):
            if s | u == 15:
                E.append((i, j)); E.append((i, j+n))
    E = list({tuple(sorted(e)) for e in E if e[0] != e[1] or True})
    return m, E
def val(V, A, tl):
    m, E = graph(V, A)
    return static(m, E, 4, target=0, tl=tl)[0]
rng = random.Random(int(b*1000)); T0 = time.time(); best = (0, None)
def feasible_mix(c1, c2, lam):
    return [lam*x+(1-lam)*y for x, y in zip(c1[0], c2[0])], [lam*x+(1-lam)*y for x, y in zip(c1[1], c2[1])]
def vval(V, A, tl):
    m, E = graph(V, A)
    return min(static(m, E, 4, target=0, tl=tl, seed=s)[0] for s in (0, 1))
while time.time()-T0 < secs/3:
    V, A = rand_cfg(rng)
    x = val(V, A, .3)
    if x > best[0]:
        x = vval(V, A, 1.5)
        if x > best[0]: best = (x, (V, A))
# hill climb by convex moves towards random vertices (stays feasible)
while time.time()-T0 < secs:
    c = rand_cfg(rng); lam = rng.choice([.9, .8, .95, .7])
    V, A = feasible_mix(best[1], c, lam)
    x = val(V, A, .3)
    if x > best[0]:
        x = vval(V, A, 1.5)
        if x > best[0]: best = (x, (V, A))
best = (vval(*best[1], 8), best[1])
print('b %.4f t %.4f d %.4f  worst found %.4f' % (b, t, d, best[0]))
V, A = best[1]
print(' V', {s: round(x, 3) for s, x in zip(ATOMS, V) if x > 1e-6}); print(' A', {s: round(x, 3) for s, x in zip(ATOMS, A) if x > 1e-6})
