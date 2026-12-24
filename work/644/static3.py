# State = three edges with empty common intersection, k=1, p_i = |E_j cap E_l|, q_i = 1-p_j-p_l.
# static(r,p): least query size t so that r-3 non-adaptive requests kill all 2-covers (local search => upper bound).
# With t given and rho>0: random replier on the confined universe, L/t < 1 means the player beats it.
# usage: python static3.py r t secs denom mode      mode = static | random ; prints L/t on the grid p in (1/denom)Z
import sys, time, random
from ortools.linear_solver import pywraplp
from randadv import supersets, maximal, minimal
from openadv import SEED

def solve(r, t, init, H, rho):
    s = pywraplp.Solver.CreateSolver('GLOP'); inf = s.infinity()
    L = s.NumVar(0, inf, 'L'); ok = supersets(r, H)
    load = [s.Constraint(-inf, 0) for _ in range(r)]
    for c in load: c.SetCoefficient(L, -1)
    cur = {h: s.NumVar(m, m, '') for h, m in init.items() if m > 1e-12}
    for i in range(3, r):
        nxt = {}
        for h, m in cur.items():
            a = s.NumVar(0, inf, ''); x = s.NumVar(0, inf, '') if rho else a
            load[i].SetCoefficient(x, 1)
            if rho:
                c = s.Constraint(0, 0); c.SetCoefficient(a, -1); c.SetCoefficient(x, 1-rho); c.SetCoefficient(m, rho)
            nxt[h | 1 << i] = a
            if ok[i+1][h]:
                b = s.NumVar(0, inf, ''); nxt[h] = b
                c = s.Constraint(0, 0); c.SetCoefficient(b, -1); c.SetCoefficient(m, 1); c.SetCoefficient(a, -1)
            else:
                c = s.Constraint(0, 0); c.SetCoefficient(m, 1); c.SetCoefficient(a, -1)
        cur = nxt
    for h, m in cur.items():
        if not H[h]: m.SetUb(0)
    s.Minimize(L)
    if s.Solve() != 0: return None
    return L.solution_value(), {h: m.solution_value() for h, m in cur.items() if m.solution_value() > 1e-9}, {h: m.reduced_cost() for h, m in cur.items() if not H[h]}

def init_state(p):
    p1, p2, p3 = p
    return {1: p1, 2: p2, 4: p3, 6: 1-p2-p3, 5: 1-p1-p3, 3: 1-p1-p2}

def search(r, t, p, T, seed, rho=0.0, target=None):
    rnd = random.Random(seed); t0 = time.time(); full = (1 << r)-1; init = init_state(p); best = None
    glob = None
    while time.time()-t0 < T:
        best = None
        for _ in range(12):
            perm = list(range(r)); rnd.shuffle(perm); sd = SEED.get(r, [])
            use = sd if rnd.random() < .5 else sd[:rnd.randrange(len(sd)+1)]
            H = maximal(r, [sum(1 << perm[i] for i in l) for l in use], rnd)
            res = solve(r, t, init, H, rho)
            if res and (best is None or res[0] < best[0][0]): best = (res, H)
        if best is None: continue
        (cur, fin, rc), H = best; stall = 0
        while time.time()-t0 < T and stall < 60:
            mins = [int(x) for x in minimal(H, r) if fin.get(int(x), 0) < 1e-9]
            if not mins: break
            cand = sorted(mins, key=lambda x: -abs(rc.get(full ^ x, 0))*(0.3+rnd.random()))
            H2 = H.copy(); cnt = rnd.choice([1, 2, 4, 8])
            for x in cand:
                y = full ^ x
                if H2[x] and all(not (x >> i & 1) or not H2[x ^ (1 << i)] for i in range(r)):
                    H2[x] = False; H2[y] = True; cnt -= 1
                    if cnt == 0: break
            res = solve(r, t, init, H2, rho); stall += 1
            if res and res[0] <= cur+1e-9:
                if res[0] < cur-1e-7: stall = 0
                H = H2; cur, fin, rc = res
        if glob is None or cur < glob[0]: glob = (cur, fin, H)
        if target and glob[0] <= target+1e-9: break
    return glob

def job(a):
    r, t, p, T, mode = a
    n = 3-sum(p); rho = 0.0 if mode == 'static' else max(0.0, (n-1-t)/(n-t))
    return p, search(r, t, p, T, 1, rho, t if mode == 'static' else None)[0]/t

if __name__ == '__main__':
    from concurrent.futures import ProcessPoolExecutor
    r = int(sys.argv[1]); t = float(eval(sys.argv[2])); T = float(sys.argv[3]); D = int(sys.argv[4]); mode = sys.argv[5]
    pts = [(a/D, b/D, c/D) for a in range(D+1) for b in range(a+1) for c in range(b+1) if a+b <= D and a/D > t/2+1e-9 and a/D < 1-1e-9]
    if len(sys.argv) > 6: h, m = map(int, sys.argv[6].split('/')); pts = [p for i, p in enumerate(pts) if i % m == h]
    pts = sorted(set(pts))
    with ProcessPoolExecutor(2) as ex: res = list(ex.map(job, [(r, t, p, T, mode) for p in pts]))
    for p, v in res: print(mode, 'r', r, 'p*%d' % D, tuple(round(x*D) for x in p), 'L/t %.4f' % v, 'ok' if v <= 1+1e-6 else '')
