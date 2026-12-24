# Exact value of the Hall-structured closing (rows R_j = A cap B_j plus assigned points y with j in M(y)), and the
# NEED-BASED version (y needs a row only if A meets B_{M(y)}; y with A cap B_M(y) partial is still assigned).
# Also adversarial maximisation over (V, A) of the Hall value by LP? Not linear (min over assignment), so: maximise by
# hill climb, value exact. usage: python hallcl.py b t secs
import sys, random, time
from ortools.linear_solver import pywraplp
b, t, secs = float(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3]); d = 2-t-2*b
ATOMS = list(range(1, 15))
def mem(s, i): return s >> i & 1
def hall(V, A, need=True):
    sv = pywraplp.Solver.CreateSolver('GLOP'); z = sv.NumVar(0, 9, '')
    load = [sum(A[k] for k, s in enumerate(ATOMS) if mem(s, j)) for j in range(4)]
    rows = [[] for _ in range(4)]
    for k, s in enumerate(ATOMS):
        Ms = [j for j in range(4) if not mem(s, j)]
        # partners of y in atom s: x in A with x in all B_j, j in M(s): atoms u containing ~s
        part = sum(A[q] for q, u in enumerate(ATOMS) if u | s == 15)
        if need and part < 1e-12: continue
        # y in A cap B_j already sits in R_j for j with s containing j - those rows don't help (j not in M)
        xs = [sv.NumVar(0, 9, '') for j in Ms]
        sv.Add(sum(xs) == V[k])
        for j, x in zip(Ms, xs): rows[j].append(x)
    for j in range(4): sv.Add(load[j]+sum(rows[j]) <= z)
    sv.Minimize(z); assert sv.Solve() == 0
    return z.solution_value()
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
def mix(c1, c2, lam):
    return [lam*x+(1-lam)*y for x, y in zip(c1[0], c2[0])], [lam*x+(1-lam)*y for x, y in zip(c1[1], c2[1])]
if __name__ == '__main__':
    rng = random.Random(7)
    for need in (False, True):
        best = (0, None); t1 = time.time()
        while time.time()-t1 < secs/2:
            c = rand_cfg(rng)
            if best[1] is not None and rng.random() < .7: c = mix(best[1], c, rng.choice([.97, .9, .8, .6]))
            x = hall(*c, need=need)
            if x > best[0]: best = (x, c)
        V, A = best[1]
        print('b %.4f t %.4f d %.4f need=%s worst Hall value %.4f' % (b, t, d, need, best[0]))
        print('  V', {s: round(x, 3) for s, x in zip(ATOMS, V) if x > 1e-6}); print('  A', {s: round(x, 3) for s, x in zip(ATOMS, A) if x > 1e-6}, flush=True)
