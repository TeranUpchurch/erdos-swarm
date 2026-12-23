"""d-regular C4-free graphs on n vertices invariant under given permutations.
usage: python sym.py n d timeout "cyc:len,len,..." [...]   one spec = one automorphism with those cycle lengths
(cycles consecutive); several specs are separate runs."""
import sys, time, threading
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def run(n, d, tl, lens):
    lens = sorted(lens); assert sum(lens) == n
    p = list(range(n)); start = []; s = 0
    for L in lens:
        start.append(s)
        for i in range(L): p[s+i] = s+(i+1) % L
        s += L
    V = [[0]*n for _ in range(n)]; cnt = 0; bad = []
    for u in range(n):
        for v in range(u+1, n):
            if V[u][v]: continue
            cnt += 1; a, b = u, v
            while not V[a][b]: V[a][b] = V[b][a] = cnt; a, b = p[a], p[b]
    cl = set()
    for u in start:
        for w in range(n):
            if w == u: continue
            for a in range(n):
                if a in (u, w): continue
                x = {-V[u][a], -V[w][a]}
                for b in range(a+1, n):
                    if b not in (u, w): cl.add(frozenset(x | {-V[u][b], -V[w][b]}))
    S = Solver('glucose4', bootstrap_with=[list(c) for c in cl]); top = cnt
    # gauge: within each block of equal cycle length L, rotate cycle j so the first cycle's vertex meets it at offset 0
    first = {}
    for u, L in zip(start, lens):
        if L == 1: continue
        if L not in first: first[L] = u; continue
        for i in range(1, L): S.add_clause([-V[first[L]][u+i], V[first[L]][u]])
    for u in start:
        e = CardEnc.equals(lits=[V[u][v] for v in range(n) if v != u], bound=d, top_id=top, encoding=EncType.seqcounter)
        top = max(top, e.nv)
        for c in e.clauses: S.add_clause(c)
    t = time.time(); tm = threading.Timer(tl, S.interrupt); tm.start()
    r = S.solve_limited(expect_interrupt=True); tm.cancel()
    cs = {L: lens.count(L) for L in sorted(set(lens))}
    print(n, d, cs, 'vars', cnt, 'result', r, '%.1fs' % (time.time()-t), flush=True)
    if r:
        m = set(S.get_model()); adj = [[v for v in range(n) if v != u and V[u][v] in m] for u in range(n)]
        ok = all(len(a) == d for a in adj) and all(len(set(adj[u]) & set(adj[v])) <= 1 for u in range(n) for v in range(u))
        print('verified', ok, adj, flush=True)

if __name__ == '__main__':
    n, d, tl = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
    for spec in sys.argv[4:]:  # e.g. 1x4+5x12
        lens = []
        for part in spec.split('+'):
            L, m = part.split('x'); lens += [int(L)]*int(m)
        run(n, d, tl, lens)
