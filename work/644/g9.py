# Game solver for Problem 644 on the confined universe after a triple with empty common intersection.
# State: list of (M, mass), M = bitmask of the edges so far that MISS these points.  Atoms are adjacent iff M's are disjoint.
# stat(atoms, s): upper bound (local search) for the least t such that s static requests kill all adjacent pairs.
# usage: python g9.py map r D secs_per_point [h/m]
import sys, time, random
import numpy as np

POP = [bin(x).count('1') for x in range(1 << 10)]
_c = {}
def tables(s):
    if s not in _c:
        N = 1 << s
        inc = np.array([[S >> i & 1 for S in range(N)] for i in range(s)], dtype=float)
        up = [sum(1 << x for x in range(N) if x & S == S) for S in range(N)]
        dn = [sum(1 << x for x in range(N) if x & S == x) for S in range(N)]
        _c[s] = (N, inc, up, dn)
    return _c[s]

def lp(m, allow, s):
    """allow: bool n x 2^s.  min max-load.  returns L, prices y, use list, atom prices"""
    N, inc, up, dn = tables(s); n = len(m); R = n+s; K = n*N; W = K+s+1
    T = np.zeros((R+1, W+1)); load = np.zeros(s); first = []
    ps = inc.sum(0)
    for v in range(n):
        c = np.where(allow[v], (load @ inc) + m[v]*ps, 1e9); j = int(c.argmin())
        if c[j] > 1e8: return None
        first.append(j); load += m[v]*inc[:, j]; T[v, v*N:(v+1)*N] = 1; T[v, W] = m[v]
        T[n:n+s, v*N:(v+1)*N] = inc - inc[:, j:j+1]
    for i in range(s): T[n+i, K+i] = 1; T[n+i, K+s] = -1; T[n+i, W] = -load[i]
    T[R, K+s] = 1
    basis = [v*N+first[v] for v in range(n)] + [K+i for i in range(s)]
    ok = np.concatenate([allow.reshape(-1), np.ones(s+1, bool)])
    def piv(r, c):
        T[r] /= T[r, c]; f = T[:, c].copy(); f[r] = 0
        nz = np.nonzero(f)[0]; T[nz] -= np.outer(f[nz], T[r]); basis[r] = c
    piv(n+int(load.argmax()), K+s)
    for it in range(500):
        z = np.where(ok, T[R, :W], 0.0)
        if it < 200: c = int(z.argmin())
        else:
            g = np.nonzero(z < -1e-9)[0]; c = int(g[0]) if len(g) else 0
        if z[c] > -1e-9: break
        col = T[:R, c]; q = np.full(R, 1e18); p = col > 1e-9
        if not p.any(): return None
        q[p] = T[:R, W][p]/col[p]; piv(int(q.argmin()), c)
    y = np.maximum(T[R, K:K+s], 0)
    use = [(b//N, b % N, T[k, W]) for k, b in enumerate(basis) if b < K and T[k, W] > 1e-9]
    return -T[R, W], y, use

def stat(atoms, s, T=1.0, target=-1.0, rnd=random, stall=25, want=False, hint=None):
    at = [a for a in atoms if a[1] > 1e-9]
    at = [a for a in at if any(a[0] & b[0] == 0 for b in at)]
    n = len(at)
    if n == 0: return (0.0, at, []) if want else 0.0
    if s == 0: return (9.0, at, []) if want else 9.0
    m = np.array([a[1] for a in at]); nb = [[w for w in range(n) if at[v][0] & at[w][0] == 0] for v in range(n)]
    N, inc, up, dn = tables(s); full = N-1; ps = inc.sum(0)
    def grow(al, order):
        for e in order:
            v = e >> s; S = e & full
            if al[v] >> S & 1: continue
            c = full ^ S
            for w in nb[v]:
                if al[w] >> c & 1 or (w == v and S == 0): break
            else: al[v] |= up[S]
        return al
    def arr(al): return np.array([[a >> S & 1 for S in range(N)] for a in al], dtype=bool)
    glob = None; t0 = time.time(); first = True
    while first or time.time()-t0 < T:
        first = False; b = rnd.random()*1.5-.5
        key = [abs(POP[e & full]-s/2-b)+rnd.random()*1.5 for e in range(n << s)]
        al = grow([0]*n, sorted(range(n << s), key=key.__getitem__)); A = arr(al); cur = lp(m, A, s)
        if cur is None: continue
        if glob is None or cur[0] < glob[0]: glob = cur
        st = 0
        while st < stall and glob[0] > target+1e-9 and time.time()-t0 < T:
            st += 1; y = cur[1]; price = y @ inc
            cost = np.where(A, price, 9.0).min(1)
            gain = np.where(A, 0.0, np.maximum(0, cost[:, None]-price))*m[:, None]; gain[:, 0] = 0
            if gain.max() < 1e-9: break
            sc = gain*np.random.random(gain.shape); e = int(sc.argmax()); v0, S0 = e//N, e % N
            a2 = list(al); d = dn[full ^ S0]
            for w in nb[v0]: a2[w] &= ~d
            a2[v0] |= up[S0]
            k2 = (price*(1+.3*np.random.random((n, N)))+.2*np.random.random((n, N))+ps*.02).reshape(-1)
            a2 = grow(a2, np.argsort(k2).tolist()); A2 = arr(a2); r = lp(m, A2, s)
            if r is None: continue
            if r[0] <= cur[0]+1e-9 or rnd.random() < .05:
                if r[0] < cur[0]-1e-7: st = max(0, st-10)
                al, A, cur = a2, A2, r
                if r[0] < glob[0]-1e-9: glob = r
        if glob is not None and glob[0] <= target+1e-9: break
    return (glob[0], at, glob[2]) if want else glob[0]

def init(p):
    a, b, c = p
    return [x for x in [(1, a), (2, b), (4, c), (6, 1-b-c), (5, 1-a-c), (3, 1-a-b)] if x[1] > 1e-9]

def reply(atoms, hit, bit):
    """hit = missed mass per atom (named + extras)"""
    out = []
    for a, h in zip(atoms, hit):
        h = min(h, a[1])
        if h > 1e-9: out.append((a[0] | 1 << bit, h))
        if a[1]-h > 1e-9: out.append((a[0], a[1]-h))
    return out

def vertices(rem, E):
    n = len(rem); res = {}
    if E >= sum(rem)-1e-12: return [list(rem)]
    def rec(e, left, used):
        for i in range(n):
            if used >> i & 1 or rem[i] < 1e-9: continue
            v = min(rem[i], left); e2 = list(e); e2[i] = v
            if left-v < 1e-12: res[tuple(round(z, 6) for z in e2)] = e2
            else: rec(e2, left-v, used | 1 << i)
    rec([0.0]*n, E, 0)
    return list(res.values()) or [[0.0]*n]

def _job(a):
    r, p, D, T = a; random.seed(1); np.random.seed(1)
    return p, stat(init([x/D for x in p]), r-3, T)

if __name__ == '__main__':
    from concurrent.futures import ProcessPoolExecutor
    r, D, T = int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
    pts = [(a, b, c) for a in range(D) for b in range(a+1) for c in range(b+1) if a+b <= D and a/D > 1/3+1e-9]
    if len(sys.argv) > 5: h, k = map(int, sys.argv[5].split('/')); pts = pts[h::k]
    with ProcessPoolExecutor(2) as ex:
        for p, v in ex.map(_job, [(r, p, D, T) for p in pts]): print('r', r, 'p*%d' % D, p, 'static t %.4f' % v, flush=True)
