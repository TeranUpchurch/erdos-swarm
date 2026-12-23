"""C4-free d-regular graphs on n vertices with a prescribed semiregular group H.
usage: python lift.py GROUP n d timeout_seconds [seed]"""
import sys, itertools, time, threading
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def direct(mods):
    els = list(itertools.product(*[range(m) for m in mods])); ix = {e: i for i, e in enumerate(els)}
    return [[ix[tuple((a+b) % m for a, b, m in zip(x, y, mods))] for y in els] for x in els]
def metac(n, m, r, s):  # a^n=1, b^m=a^s, b a b^-1=a^r ; elements a^i b^j
    ix = lambda i, j: i*m+j
    T = [[0]*(n*m) for _ in range(n*m)]
    for i in range(n):
        for j in range(m):
            for k in range(n):
                for l in range(m):
                    e = i+k*pow(r, j, n); f = j+l
                    if f >= m: f -= m; e += s
                    T[ix(i, j)][ix(k, l)] = ix(e % n, f)
    return T
G = {'1': direct([1]), 'Z2': direct([2]), 'Z3': direct([3]), 'Z4': direct([4]), 'V4': direct([2, 2]), 'Z8': direct([8]),
     'Z4Z2': direct([4, 2]), 'E8': direct([2, 2, 2]), 'D8': metac(4, 2, 3, 0), 'Q8': metac(4, 2, 3, 2),
     'Z16': direct([16]), 'Z7': direct([7]), 'Z9': direct([9]), 'Z5': direct([5]), 'Z6': direct([6])}

def prod(A, B):
    m = len(B); N = len(A)*m
    return [[A[x//m][y//m]*m+B[x % m][y % m] for y in range(N)] for x in range(N)]
def pauli():
    ix = lambda t, a, b: t*4+2*a+b
    E = [(t, a, b) for t in range(4) for a in range(2) for b in range(2)]
    return [[ix((t+s+2*a*d) % 4, a ^ c, b ^ d) for (s, c, d) in E] for (t, a, b) in E]
G.update({'Z8Z2': metac(8, 2, 1, 0), 'Z4Z4': metac(4, 4, 1, 0), 'D16': metac(8, 2, 7, 0), 'SD16': metac(8, 2, 3, 0),
          'M16': metac(8, 2, 5, 0), 'Q16': metac(8, 2, 7, 4), 'Z4sZ4': metac(4, 4, 3, 0), 'Q8Z2': prod(G['Q8'], G['Z2']), 'Pauli': pauli()})
for _k, _T in G.items():  # sanity: Latin square and associativity
    _h = range(len(_T)); assert all(sorted(r) == list(_h) for r in _T)
    assert all(_T[_T[a][b]][c] == _T[a][_T[b][c]] for a in _h for b in _h for c in _h), _k

def build(T, n, d):
    h = len(T); r = n//h; assert r*h == n
    inv = [row.index(0) for row in T]
    # vertex (i,x) id i*h+x ; H acts by left mult ; edge (i,x)-(j,y) class (i,j,x^-1 y)
    var = {}; cnt = 0
    V = [[0]*n for _ in range(n)]
    for i in range(r):
        for j in range(i, r):
            for g in range(h):
                if i == j and g == 0: continue
                key = (i, j, g) if i < j else (i, i, min(g, inv[g]))
                if key not in var: cnt += 1; var[key] = cnt
    for u in range(n):
        i, x = divmod(u, h)
        for v in range(n):
            if u == v: continue
            j, y = divmod(v, h)
            if i <= j: g = T[inv[x]][y]; key = (i, j, g) if i < j else (i, i, min(g, inv[g]))
            else: g = T[inv[y]][x]; key = (j, i, g)
            V[u][v] = var[key]
    cl = set()
    for i in range(r):
        u = i*h
        for w in range(n):
            if w == u or w//h < i: continue
            for a in range(n):
                if a in (u, w): continue
                for b in range(a+1, n):
                    if b in (u, w): continue
                    cl.add(tuple(sorted({-V[u][a], -V[w][a], -V[u][b], -V[w][b]})))
    return V, cnt, cl

def main():
    name, n, d, tl = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
    T = G[name]; h = len(T); r = n//h
    V, top, cl = build(T, n, d); nv = top
    S = Solver('cadical195', bootstrap_with=[list(c) for c in cl]) if False else Solver('glucose4', bootstrap_with=[list(c) for c in cl])
    for i in range(1, r):  # gauge: relabel orbit i so that vertex 0 ~ (i,id) whenever it meets orbit i
        for g in range(1, h): S.add_clause([-V[0][i*h+g], V[0][i*h]])
    for i in range(r):
        lits = [V[i*h][v] for v in range(n) if v != i*h]
        e = CardEnc.equals(lits=lits, bound=d, top_id=top, encoding=EncType.seqcounter)
        top = max(top, e.nv)
        for c in e.clauses: S.add_clause(c)
    t = time.time()
    tm = threading.Timer(tl, S.interrupt); tm.start()
    res = S.solve_limited(expect_interrupt=True); tm.cancel()
    print(name, n, d, 'vars', nv, 'clauses', len(cl), 'result', res, 'time %.1f' % (time.time()-t), flush=True)
    if res:
        m = set(x for x in S.get_model() if x > 0)
        adj = [[v for v in range(n) if v != u and V[u][v] in m] for u in range(n)]
        ok = all(len(a) == d for a in adj) and all(len(set(adj[u]) & set(adj[v])) <= 1 for u in range(n) for v in range(u))
        print('verified', ok, adj)
if __name__ == '__main__': main()
