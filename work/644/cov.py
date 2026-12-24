# Corrected static evaluator (upper bounds, by local search with exact LPs). Problem 644.
# Atoms with masses and a graph of bad pairs; s rows; every bad pair must lie in one row; minimise the max row load.
# Atoms without bad pairs are ignored (this fixes the bug of exact_static.py).
import random, sys, time
from ortools.linear_solver import pywraplp

_C = {}
def comp(s):
    if s not in _C:
        N = 1 << s
        _C[s] = [sum(1 << T for T in range(1, N) if T & S) for S in range(N)]
    return _C[s]
def bits(x):
    while x:
        b = x & -x; yield b.bit_length()-1; x ^= b

def lp(mass, fam, s):
    """fam[a] = bitset of masks. returns value, support, row duals"""
    sv = pywraplp.Solver.CreateSolver('GLOP')
    z = sv.NumVar(0, sv.infinity(), '')
    rows = [sv.Constraint(-sv.infinity(), 0) for _ in range(s)]
    for r in rows: r.SetCoefficient(z, -1)
    v = []
    for a, m in enumerate(mass):
        c = sv.Constraint(m, m)
        for S in bits(fam[a]):
            x = sv.NumVar(0, sv.infinity(), ''); c.SetCoefficient(x, 1)
            for j in range(s):
                if S >> j & 1: rows[j].SetCoefficient(x, 1)
            v.append((a, S, x))
    sv.Objective().SetCoefficient(z, 1); sv.Objective().SetMinimization()
    st = sv.Solve()
    assert st == 0, st
    sup = [0]*len(mass); sol = []
    for a, S, x in v:
        if x.solution_value() > 1e-9: sup[a] |= 1 << S; sol.append((a, S, x.solution_value()))
    return z.solution_value(), sup, [-r.dual_value() for r in rows], sol

def extend(fam, nb, s, rng):
    C = comp(s); full = C[(1 << s)-1]
    fam = fam[:]
    allow = []
    for a in range(len(fam)):
        A = full
        for b in nb[a]:
            for T in bits(fam[b]): A &= C[T]
        allow.append(A)
    order = list(range(len(fam)));
    # random interleaving
    pend = [(a, S) for a in order for S in bits(allow[a] & ~fam[a])]
    rng.shuffle(pend)
    # prefer small masks
    pend.sort(key=lambda q: bin(q[1]).count('1') + rng.random()*1.5)
    for a, S in pend:
        if allow[a] >> S & 1:
            fam[a] |= 1 << S
            for b in nb[a]: allow[b] &= C[S]
    return fam

def static(mass, edges, s, target=0.0, tl=5.0, seed=0, start=None, pool=None):
    """returns best value, solution list. pool: list of families (bitsets per atom) to try first."""
    n = len(mass); rng = random.Random(seed); C = comp(s); full = (1 << s)-1
    edges = [(a, b) for a, b in edges if mass[a] > 1e-9 and mass[b] > 1e-9]
    act = sorted({v for e in edges for v in e}); idx = {a: i for i, a in enumerate(act)}
    if not act: return 0.0, []
    ms = [mass[a] for a in act]; nb = [[] for _ in act]
    for a, b in edges: nb[idx[a]].append(idx[b]); nb[idx[b]].append(idx[a])
    best = 9; bsol = None; t0 = time.time(); bfam = None
    for P in (pool or []):
        f = [P[a] for a in act]
        v, sup, d, sol = lp(ms, f, s)
        if v < best: best, bsol, bfam = v, sol, sup
        if best <= target+1e-9: return best, [(act[a], S, x) for a, S, x in bsol], unpack(bfam, act, n, full)
    cur = None
    base = [1 << full]*len(act)
    stall = 0
    while time.time()-t0 < tl and best > target+1e-9:
        if cur is None or stall > 150:
            if bfam and rng.random() < .4: cur = bfam
            else: cur = extend(base, nb, s, rng)
            cv, cur, cd, sol = lp(ms, extend([c | 1 << full for c in cur], nb, s, rng), s); stall = 0
            if cv < best-1e-9: best, bsol, bfam = cv, sol, cur
        fam = cur[:]
        for _ in range(rng.choice([1, 1, 2, 3])):
            # choose atom, mask with cheap dual price
            a = rng.randrange(len(act));
            price = min(sum(cd[j] for j in range(s) if S >> j & 1) for S in bits(cur[a]))
            cand = [S for S in range(1, full+1) if not fam[a] >> S & 1 and sum(cd[j] for j in range(s) if S >> j & 1) < price-1e-7]
            if not cand: cand = [rng.randrange(1, full+1)]
            S = rng.choice(cand)
            fam[a] |= 1 << S
            for b in nb[a]: fam[b] &= C[S]
        fam = [c | 1 << full for c in fam]
        v, sup, d, sol = lp(ms, extend(fam, nb, s, rng), s)
        if v < cv-1e-7: stall = 0
        else: stall += 1
        if v <= cv + (0.004 if rng.random() < .15 else 1e-7): cv, cur, cd = v, sup, d
        if v < best-1e-9: best, bsol, bfam = v, sol, sup
    return best, [(act[a], S, x) for a, S, x in bsol], unpack(bfam, act, n, full)

def unpack(f, act, n, full):
    out = [1 << full]*n
    for a, x in zip(act, f): out[a] = x | 1 << full
    return out

E6 = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)]
def triple(p):
    return list(p)+[1-p[1]-p[2], 1-p[0]-p[2], 1-p[0]-p[1]]

if __name__ == '__main__':
    tl = float(sys.argv[1])
    from fractions import Fraction as Fr
    for q in sys.argv[2:]:
        p = [float(Fr(x)) for x in q.split(',')]
        t0 = time.time()
        r = static(triple(p), E6, 6, target=0.0, tl=tl)
        print(q, round(r[0], 5), [(['P1','P2','P3','Q1','Q2','Q3'][a], ''.join(str(j) for j in range(6) if S >> j & 1), round(x, 4)) for a, S, x in r[1]], flush=True)
