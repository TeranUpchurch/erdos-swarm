# Random replier AFTER the forced opening E_1 cup E_2 = U.  Scale k = 1, |U| = n in [1+t, 2], target query size t.
# Points: missed by E_1 only (mass n-1), by E_2 only (n-1), by neither (2-n).
# Steps 3..r: the player names a set, the reply also removes a fraction rho = (n-1-t)/(n-t) of the rest.
# For fixed intersecting H, L = least possible max named mass is an LP (always feasible).  Player beats this replier iff L <= t.
# usage: python openadv.py r t secs seeds n1 n2 ...        (2 processes; time = secs*seeds*#n/2)
import sys, time, random
from ortools.linear_solver import pywraplp
from randadv import supersets, maximal, minimal

W = lambda s: [tuple(map(int, w)) for w in s.split()]
SEED = {6: W('024 035 125 134'), 7: W('012 034 056 135 146 236 245'), 8: W('014 025 345 1236 456 247 157 0367'),
        9: W('1234 035 256 0467 028 368 1578'),
        12: [(x, 3+y, 6+(x+y)%3, 9+(x+2*y)%3) for x in range(3) for y in range(3)]}

def solve(r, t, n, H):
    rho = (n-1-t)/(n-t)
    s = pywraplp.Solver.CreateSolver('GLOP'); inf = s.infinity()
    L = s.NumVar(0, inf, 'L'); ok = supersets(r, H)
    load = [s.Constraint(-inf, 0) for _ in range(r)]
    for c in load: c.SetCoefficient(L, -1)
    cur = {}
    for h, m in ((1, n-1), (2, n-1), (0, 2-n)):
        if m > 1e-12: cur[h] = s.NumVar(m, m, '')
    for i in range(2, r):
        nxt = {}
        for h, m in cur.items():
            a = s.NumVar(0, inf, ''); x = s.NumVar(0, inf, '')       # x named; a = x + rho*(m-x)
            load[i].SetCoefficient(x, 1)
            c = s.Constraint(0, 0); c.SetCoefficient(a, -1); c.SetCoefficient(x, 1-rho); c.SetCoefficient(m, rho)
            nxt[h | 1 << i] = a
            b = s.NumVar(0, inf if ok[i+1][h] else 0, '')              # b = m - a
            c = s.Constraint(0, 0); c.SetCoefficient(b, -1); c.SetCoefficient(m, 1); c.SetCoefficient(a, -1)
            nxt[h] = b
        cur = nxt
    for h, m in cur.items():
        if not H[h]: m.SetUb(0)
    s.Minimize(L)
    if s.Solve() != 0: return None
    return L.solution_value(), {h: m.solution_value() for h, m in cur.items() if m.solution_value() > 1e-9}, {h: m.reduced_cost() for h, m in cur.items() if not H[h]}

def search(r, t, n, T, seed):
    rnd = random.Random(seed); t0 = time.time(); full = (1 << r)-1
    best = None; cnt_lp = 0
    # try several relabelled seeds, keep the best start, then flip minimal members with zero final mass
    while best is None or time.time()-t0 < T*0.3:
        perm = list(range(r)); rnd.shuffle(perm)
        sd = SEED.get(r, [])
        use = sd if rnd.random() < .7 else sd[:rnd.randrange(len(sd)+1)]
        H = maximal(r, [sum(1 << perm[i] for i in l) for l in use], rnd)
        res = solve(r, t, n, H); cnt_lp += 1
        if res and (best is None or res[0] < best[0][0]): best = (res, H)
    (cur, fin, rc), H = best; start = cur
    while time.time()-t0 < T:
        mins = [int(x) for x in minimal(H, r) if fin.get(int(x), 0) < 1e-9]
        if not mins: break
        cand = sorted(mins, key=lambda x: -abs(rc.get(full ^ x, 0))*(0.5+rnd.random()))
        H2 = H.copy(); cnt = rnd.choice([1, 2, 4, 8, 16])
        for x in cand:
            y = full ^ x
            if H2[x] and all(not (x >> i & 1) or not H2[x ^ (1 << i)] for i in range(r)):
                H2[x] = False; H2[y] = True; cnt -= 1
                if cnt == 0: break
        res = solve(r, t, n, H2); cnt_lp += 1
        if res and res[0] <= cur+1e-9: H = H2; cur, fin, rc = res
    return start, cur, cnt_lp

def job(a): return a[2], a[4], search(*a)

if __name__ == '__main__':
    from concurrent.futures import ProcessPoolExecutor
    r = int(sys.argv[1]); t = float(eval(sys.argv[2])); T = float(sys.argv[3]); ns = int(sys.argv[4])
    jobs = [(r, t, float(x), T, s) for x in sys.argv[5:] for s in range(1, ns+1)]
    with ProcessPoolExecutor(2) as ex: res = list(ex.map(job, jobs))
    for x in sys.argv[5:]:
        g = sorted((v[1], v[0], v[2]) for n, s, v in res if n == float(x))
        print('r', r, 't %.4f' % t, 'n', x, 'best L/t %.5f' % (g[0][0]/t), 'PLAYER WINS' if g[0][0] <= t+1e-7 else 'not beaten', 'all', [round(a[0]/t, 4) for a in g], 'LPs', [a[2] for a in g], flush=True)
