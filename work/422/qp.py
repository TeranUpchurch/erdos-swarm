# CP-SAT search for quasi-periodic solutions G(n+p)=G(n)+s_{n mod p} of the Q-recurrence
# slopes s = t*p/q ; class with t=q sends its parent to a fixed index e whose value W[e]>=1 is free.
import sys, math, time
from ortools.sat.python import cp_model
def solve(p, q, need, tl=100, cmax=None, minfrac=0, log=False):
    m = cp_model.CpModel(); u = p//q; C = cmax or 2*p
    t = [m.NewIntVar(0, q, f't{r}') for r in range(p)]
    c = [m.NewIntVar(-C, C, f'c{r}') for r in range(p)]
    isT = [[m.NewBoolVar('') for _ in range(q+1)] for r in range(p)]
    for r in range(p):
        m.AddExactlyOne(isT[r]); m.Add(t[r] == sum(i*isT[r][i] for i in range(q+1)))
        m.Add(c[r] >= 1).OnlyEnforceIf(isT[r][0])
    ks = list(range(-q, q)); lo = -p*q-2*p-C-p; hi = p*q+C+p
    def G(n):
        a, b = divmod(n, p); return u*a*t[b]+c[b]
    tab = [G(n) for n in range(lo, hi+1)]
    W = [m.NewIntVar(1, 2*p, '') for e in range(-C-2, C+p+2)]
    VM = 10*p*(q+2)
    con = {}
    for r in range(p):
        for d in (1, 2):
            a, b = divmod(r-d, p)
            for k in ks:
                P = m.NewIntVar(lo, hi, ''); m.Add(P == p*k+r-(u*(k+a)*t[b]+c[b]))
                v = m.NewIntVar(-VM, VM, ''); con[r, d, k] = v
                g = m.NewIntVar(-VM, VM, ''); m.AddElement(P-lo, tab, g)
                m.Add(v == g).OnlyEnforceIf(isT[b][q].Not())
                if k == ks[0]:
                    e = m.NewIntVar(-C-2, C+p+1, ''); m.Add(e == r-a*p-c[b]).OnlyEnforceIf(isT[b][q])
                    w = m.NewIntVar(1, 2*p, ''); m.AddElement(e+C+2, W, w)
                m.Add(v == w).OnlyEnforceIf(isT[b][q])
        for k in ks:
            m.Add(con[r, 1, k]+con[r, 2, k] == u*k*t[r]+c[r])
    # coverage of residues
    L = 1
    for i in range(1, q+1): L = math.lcm(L, i*u)
    cov = [[] for _ in range(L)]
    for r in range(p):
        for i in range(1, q+1):
            s = i*u; z = [m.NewBoolVar('') for _ in range(s)]
            m.Add(sum(z) == isT[r][i])
            j = m.NewIntVar(-C-1, C+1, '')
            m.Add(c[r] == s*j+sum(x*z[x] for x in range(s))).OnlyEnforceIf(isT[r][i])
            for x in range(s):
                for y in range(x, L, s): cov[y].append(z[x])
    hit = [m.NewBoolVar('') for _ in range(L)]
    for y in range(L): m.AddBoolOr(cov[y]+[hit[y].Not()])
    if need == 1: m.Add(sum(hit) == L)
    elif need == 2: m.Add(sum(isT[r][i] for r in range(p) for i in range(1, q)) >= 1)
    else: m.Maximize(sum(hit))
    S = cp_model.CpSolver(); S.parameters.max_time_in_seconds = tl; S.parameters.num_workers = 1
    st = S.Solve(m)
    if st in (2, 4):
        return S.StatusName(st), sum(S.Value(h) for h in hit), L, [S.Value(x) for x in t], [S.Value(x) for x in c], {e-C-2: S.Value(w) for e, w in enumerate(W)}
    return S.StatusName(st), None
if __name__ == '__main__':
    q = int(sys.argv[1]); need = int(sys.argv[2]); tl = float(sys.argv[3])
    for p in map(int, sys.argv[4].split(',')):
        T = time.time(); r = solve(p, q, need, tl); print('p', p, 'q', q, *r[:5], round(time.time()-T, 1), flush=True)
