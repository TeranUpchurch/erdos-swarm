# see types.md.  usage: python word.py need(1=full coverage,0=maximize) seconds T1,T2,...
import sys, time
from ortools.sat.python import cp_model
def solve(T, need, tl, seed=0):
    m = cp_model.CpModel(); B = lambda: m.NewBoolVar(''); N = range(T); KM = 4*T
    x = [B() for _ in N]; s = [B() for _ in N]            # x: slope one; s: nonconstant value/defect
    Y = [[B() for _ in N] for _ in N]
    K = [m.NewIntVar(1, KM, '') for _ in N]
    for r in N:
        m.AddBoolOr(Y[r])
        m.Add(sum(Y[r]) == 1).OnlyEnforceIf(s[r].Not())
        j = m.NewIntVar(0, 8, '')
        m.Add(K[r] == T*j+sum(v*Y[r][v] for v in N)).OnlyEnforceIf([x[r].Not(), s[r].Not()])
    for r in N:
        X = {}; NC = {}; KC = {}; RC = {}
        for d in (1, 2):
            b = (r-d) % T
            X[d], NC[d] = B(), B(); KC[d] = m.NewIntVar(1, KM, ''); RC[d] = [B() for _ in N]
            m.AddBoolOr(RC[d])
            fixed = [x[b], s[b].Not()]
            m.Add(X[d] == 0).OnlyEnforceIf(x[b])
            m.Add(NC[d] == 0).OnlyEnforceIf(fixed)
            j = m.NewIntVar(0, 8, '')
            m.Add(sum(RC[d]) == 1).OnlyEnforceIf(NC[d].Not(), X[d].Not())
            m.Add(KC[d] == T*j+sum(v*RC[d][v] for v in N)).OnlyEnforceIf(NC[d].Not(), X[d].Not())
            for v in N:
                e = (r-v) % T; y = Y[b][v]
                for cond in ([x[b].Not()], [s[b]]):       # parent large, or slow
                    big = cond[0] is not s[b]
                    C = cond+[y]
                    if big: m.Add(X[d] == x[e]).OnlyEnforceIf(C)
                    for z in N: m.AddBoolOr([c.Not() for c in C]+[Y[e][z].Not(), RC[d][z]])
                    m.Add(NC[d] == 0).OnlyEnforceIf(C+[x[e].Not(), s[e].Not()])
                    m.Add(KC[d] == K[e]).OnlyEnforceIf(C+[x[e].Not(), s[e].Not()])
                    m.Add(NC[d] == 1).OnlyEnforceIf(C+[s[e]])
                    if big: m.Add(NC[d] == s[b]).OnlyEnforceIf(C+[x[e], s[e].Not()])  # n-Q-const
                    else: m.Add(NC[d] == 1).OnlyEnforceIf(C+[x[e]])
        m.Add(x[r] == X[1]+X[2])
        # forbid two large-parent slow summands (S+S doubles each generation, so the slope would not stay small)
        m.AddBoolOr([x[(r-1) % T], x[(r-2) % T], x[r], NC[1].Not(), NC[2].Not()])
        # n - const - const' + S would exceed n unless the small predecessor is itself S or parent defect slow
        for d, o in ((1, 2), (2, 1)):
            b = (r-d) % T
            for v in N:
                m.AddBoolOr([X[d].Not(), NC[o].Not(), Y[b][v].Not(), s[b], s[(r-v) % T]])
        m.AddImplication(s[r], NC[1]).OnlyEnforceIf(NC[2].Not(), x[r].Not())
        m.AddImplication(NC[1], s[r]); m.AddImplication(NC[2], s[r])
        # x=1,s=1 without nonconst input is allowed (loop with w<c)
        m.Add(K[r] == KC[1]+KC[2]).OnlyEnforceIf([x[r].Not(), s[r].Not()])
        for a in N:
            for b in N: m.AddBoolOr([RC[1][a].Not(), RC[2][b].Not(), Y[r][(a+b) % T]])
    hit = [B() for _ in N]
    for v in N:
        L = []
        for r in N:
            q = B(); m.AddImplication(q, Y[r][v]); m.AddBoolOr([q.Not(), x[r], s[r]]); L.append(q)
        m.AddBoolOr(L+[hit[v].Not()])
    if need == 2:      # at least one constant class and one S class, full coverage
        zs = []
        for r in N:
            c = B(); m.AddImplication(c, x[r].Not()); m.AddImplication(c, s[r].Not()); zs.append(c)
        m.AddBoolOr(zs)
    if need: m.Add(sum(hit) == T)
    else: m.Maximize(sum(hit))
    S = cp_model.CpSolver(); S.parameters.max_time_in_seconds = tl; S.parameters.num_workers = 1; S.parameters.random_seed = seed
    st = S.Solve(m); V = S.Value
    if st not in (2, 4): return S.StatusName(st), None, None
    out = []
    for r in N:
        R = [v for v in N if V(Y[r][v])]
        out.append(('Fs' if V(s[r]) else 'F') if V(x[r]) else ('S' if V(s[r]) else 'C%d' % V(K[r])))
        out[-1] += str(R)
    return S.StatusName(st), sum(map(V, hit)), out
if __name__ == '__main__':
    for T in map(int, sys.argv[3].split(',')):
        t = time.time(); print(T, *solve(T, int(sys.argv[1]), float(sys.argv[2])), round(time.time()-t, 1), flush=True)
