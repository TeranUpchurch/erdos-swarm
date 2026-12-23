# SAT: Q on [M..N], recurrence for n>L (parents must be >=M), steps Q(n)-Q(n-T) in S, |2Q(n)-n|<=W.
# usage: python slow.py T "0,1,2" W M L N mod3 [show]
import sys, time
from pysat.solvers import Cadical153
def solve(T, S, W, M, L, N, mod3):
    cnt = 0; var = {}; cl = Cadical153()
    def new():
        nonlocal cnt; cnt += 1; return cnt
    dom = {}
    for n in range(M, N+1):
        dom[n] = [q for q in range(1, n+1) if abs(2*q-n) <= W and (not mod3 or (2*q-n) % 3 == 0)]
        for q in dom[n]: var[n, q] = new()
        vs = [var[n, q] for q in dom[n]]; cl.add_clause(vs)
        for i in range(len(vs)):
            for j in range(i): cl.add_clause([-vs[i], -vs[j]])
    for n in range(M+T, N+1):
        for q in dom[n]: cl.add_clause([-var[n, q]]+[var[n-T, q-s] for s in S if (n-T, q-s) in var])
    for n in range(L+1, N+1):
        C = {}
        for d in (1, 2):
            C[d] = {}
            for q in dom[n-d]:
                e = n-q
                if e < M: cl.add_clause([-var[n-d, q]]); continue
                for v in dom[e]:
                    c = C[d].setdefault(v, None) or new(); C[d][v] = c
                    cl.add_clause([-var[n-d, q], -var[e, v], c])
        for v, c in C[1].items():
            for w, e in C[2].items():
                cl.add_clause([-c, -e]+([var[n, v+w]] if (n, v+w) in var else []))
    ok = cl.solve()
    if not ok: return None
    m = set(x for x in cl.get_model() if x > 0)
    return [next(q for q in dom[n] if var[n, q] in m) for n in range(M, N+1)]
if __name__ == '__main__':
    T, W, M, L, N, m3 = int(sys.argv[1]), *map(int, sys.argv[3:8]); S = list(map(int, sys.argv[2].split(',')))
    t0 = time.time(); last = None
    while time.time()-t0 < 40:      # grow N by 15% until UNSAT
        r = solve(T, S, W, M, L, N, m3)
        print('N', N, 'N/L %.2f' % (N/L), 'SAT' if r else 'UNSAT', round(time.time()-t0, 1), flush=True)
        if not r: break
        last = r; N = int(N*1.15)+1
    if last and len(sys.argv) > 8: print('D from M:', [2*q-(M+i) for i, q in enumerate(last)])
