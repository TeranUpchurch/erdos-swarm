# The "random replier" as a one-player linear problem.
# Universe of mass U; player names mass 1 at each of r steps, the reply adds a random fraction rho of everything else
# in every history atom.  Player wins iff final histories lie in an intersecting family H on [r].
# V(rho,H) = max U is an LP.  The player beats the random replier for edge size k (query size 1) iff
#   k*(rho) = (V-1)(1-rho) >= k     where rho = (U-k-1)/(U-1).
# Local search over maximal intersecting H: flip a minimal member with zero final mass to its complement.
# usage: python randadv.py r rho seconds seed
import sys, time, random
import numpy as np
from ortools.linear_solver import pywraplp

def solve(r, rho, H, final_dual=False):
    s = pywraplp.Solver.CreateSolver('GLOP'); inf = s.infinity()
    U = s.NumVar(0, inf, 'U')
    expr = {0: {U: 1.0}}               # mass at history as a list of var->coef, via explicit variables
    load = [s.Constraint(-inf, 1.0) for _ in range(r)]
    cur = {0: U}
    # variables m_i(h) with flow equalities
    ok = supersets(r, H)
    for i in range(r):
        nxt = {}
        for h, m in cur.items():
            h1 = h | (1 << i)
            n = s.NumVar(0, inf, ''); w = s.NumVar(0, inf, '')   # named, not named
            c = s.Constraint(0, 0); c.SetCoefficient(m, -1); c.SetCoefficient(n, 1); c.SetCoefficient(w, 1)
            load[i].SetCoefficient(n, 1)
            a = s.NumVar(0, inf, ''); c = s.Constraint(0, 0)
            c.SetCoefficient(a, -1); c.SetCoefficient(n, 1); c.SetCoefficient(w, rho); nxt[h1] = a
            if ok[i + 1][h]:
                b = s.NumVar(0, inf, ''); c = s.Constraint(0, 0)
                c.SetCoefficient(b, -1); c.SetCoefficient(w, 1 - rho); nxt[h] = b
            else:
                w.SetUb(0)
        cur = nxt
    cons = {}
    for h, m in cur.items():
        if not H[h]: m.SetUb(0)
    s.Maximize(U)
    if s.Solve() != 0: return None
    return U.solution_value(), {h: m.solution_value() for h, m in cur.items() if m.solution_value() > 1e-9}, {h: m.reduced_cost() for h, m in cur.items() if not H[h]}

def supersets(r, H):
    # ok[i][h]: history h on first i steps can still finish in H (H is an up-set: take all later steps)
    res = []
    for i in range(r + 1):
        rest = ((1 << r) - 1) ^ ((1 << i) - 1)
        res.append([bool(H[h | rest]) for h in range(1 << i)])
    return res

def maximal(r, seeds, rnd):
    N = 1 << r; full = N - 1; H = np.zeros(N, dtype=bool)
    order = list(seeds); rest = list(range(1, N)); rnd.shuffle(rest); rest.sort(key=lambda x: -bin(x).count('1'))
    pairs = []
    mem = []
    def up(a):
        for x in range(N):
            if x & a == a: H[x] = True
    for a in seeds: up(a)
    small = [x for x in range(1, N) if bin(x).count('1') <= r // 2]; rnd.shuffle(small)
    small.sort(key=lambda x: -bin(x).count('1'))
    for x in small:           # decide complementary pairs, larger 'small' sets first
        c = full ^ x
        if H[x] or H[c]: continue
        # adding x allowed iff no member inside c, i.e. c not in up-set: true here.  choose larger side unless tie
        if bin(x).count('1') * 2 == r and rnd.random() < .5: x, c = c, x
        up(c)
    return H

def minimal(H, r):
    return [x for x in np.nonzero(H)[0] if all(not (x >> i & 1) or not H[x ^ (1 << i)] for i in range(r))]

def search(r, rho, T, seed, seeds, verbose=True):
    rnd = random.Random(seed); t0 = time.time(); H = maximal(r, seeds, rnd)
    full = (1 << r) - 1; best, fin, rc = solve(r, rho, H); start = best
    fails = 0
    while time.time() - t0 < T:
        mins = [int(x) for x in minimal(H, r) if fin.get(int(x), 0) < 1e-9]
        if not mins: break
        cand = sorted(mins, key=lambda x: -abs(rc.get(full ^ x, 0)) * (0.5 + rnd.random()))
        H2 = H.copy();
        cnt = rnd.choice([1, 2, 4, 8, 16])
        for x in cand:
            y = full ^ x
            if H2[x] and all(not (x >> i & 1) or not H2[x ^ (1 << i)] for i in range(r)):
                H2[x] = False; H2[y] = True; cnt -= 1
                if cnt == 0: break
        res = solve(r, rho, H2)
        if res is None: continue
        if res[0] >= best - 1e-9:
            if res[0] > best + 1e-7: fails = 0
            H = H2; best, fin, rc = res
        fails += 1
    return start, best, fin, H

if __name__ == '__main__':
    r = int(sys.argv[1]); rho = float(sys.argv[2]); T = float(sys.argv[3]); seed = int(sys.argv[4])
    rnd = random.Random(seed); perm = list(range(r)); rnd.shuffle(perm)
    if len(sys.argv) > 5: perm = list(map(int, sys.argv[5].split(',')))
    seeds = []
    if r == 7: L = [(0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,6),(2,3,6),(2,4,5)]; seeds = [sum(1 << perm[i] for i in l) for l in L]
    if r == 6: seeds = [sum(1 << perm[i] for i in l) for l in [(0,2,4),(0,3,5),(1,2,5),(1,3,4)]]
    if r == 12:
        for x in range(3):
            for y in range(3):
                seeds.append(sum(1 << perm[i] for i in (x, 3 + y, 6 + (x + y) % 3, 9 + (x + 2 * y) % 3)))
    if r == 8:
        seeds = [sum(1 << perm[int(c)] for c in w) for w in '014 025 345 1236 456 247 157 0367'.split()]
    if r == 9:
        seeds = [sum(1 << perm[int(c)] for c in w) for w in '1234 035 256 0467 028 368 1578'.split()]
    a, b, fin, H = search(r, rho, T, seed, seeds)
    print(r, 'rho', rho, 'perm', perm, 'V start %.5f end %.5f' % (a, b), 'k* start %.5f end %.5f' % ((a - 1) * (1 - rho), (b - 1) * (1 - rho)), flush=True)
