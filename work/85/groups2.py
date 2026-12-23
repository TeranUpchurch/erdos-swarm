"""2-groups as iterated central extensions by Z2, deduplicated by a WL-type invariant."""
import numpy as np, hashlib

def gens(T):
    n = len(T); H = {0}; gs = []
    while len(H) < n:
        g = min(x for x in range(n) if x not in H); gs.append(g); H = {0}; fr = [0]
        while fr:
            x = fr.pop()
            for s in gs:
                y = int(T[x][s])
                if y not in H: H.add(y); fr.append(y)
    return gs

def nullspace(rows, m):
    piv = {}
    for r in rows:
        while r:
            b = r.bit_length()-1
            if b in piv: r ^= piv[b]
            else: piv[b] = r; break
    for b in sorted(piv):  # full reduction: lower pivots first
        r = piv[b]
        for c in list(piv):
            if c < b and r >> c & 1: r ^= piv[c]
        piv[b] = r
    out = []
    for f in range(m):
        if f in piv: continue
        v = 1 << f
        for b, r in piv.items():
            if r >> f & 1: v |= 1 << b
        out.append(v)
    return out

def H2(T):
    n = len(T); ix = lambda a, b: a*n+b; rows = [1 << ix(0, a) for a in range(n)]+[1 << ix(a, 0) for a in range(n)]
    for c in gens(T):
        for a in range(n):
            for b in range(n):
                r = 0
                for t in (ix(a, b), ix(T[a][b], c), ix(b, c), ix(a, T[b][c])): r ^= 1 << t
                rows.append(r)
    Z = nullspace(rows, n*n)
    B = []
    for g in range(1, n):
        v = 0
        for a in range(n):
            for b in range(n):
                if (a == g) ^ (b == g) ^ (T[a][b] == g): v |= 1 << ix(a, b)
        B.append(v)
    piv = {}
    def red(r):
        while r:
            b = r.bit_length()-1
            if b in piv: r ^= piv[b]
            else: return r
        return 0
    for v in B:
        r = red(v)
        if r: piv[r.bit_length()-1] = r
    reps = []
    for v in Z:
        r = red(v)
        if r: piv[r.bit_length()-1] = r; reps.append(v)
    return [np.array([v >> i & 1 for i in range(n*n)], dtype=np.uint8).reshape(n, n) for v in reps]

def extend(T, f):
    n = len(T); T = np.asarray(T)
    # element (g,e) -> 2g+e
    R = np.zeros((2*n, 2*n), dtype=int)
    for e in range(2):
        for d in range(2): R[e::2, d::2] = 2*T+(f ^ e ^ d)
    return R

def invariant(T, rounds=3):
    n = len(T); sq = T[np.arange(n), np.arange(n)]
    comm = (T == T.T).sum(1); roots = np.bincount(sq, minlength=n)
    keys = list(zip((np.arange(n) == 0).tolist(), comm.tolist(), roots.tolist()))
    def canon(k):
        u = {x: i for i, x in enumerate(sorted(set(k)))}; return np.array([u[x] for x in k])
    c = canon(keys); hist = [sorted(keys)]
    for _ in range(rounds):
        M = np.sort(c[None, :]*n*n+c[T]*n+c[T.T], axis=1)
        k = [(int(c[x]), int(c[sq[x]]), M[x].tobytes()) for x in range(n)]
        hist.append(sorted(k)); c2 = canon(k)
        if c2.max() == c.max(): break
        c = c2
    return hashlib.md5(repr(hist).encode()).hexdigest()

def layer(groups, maxinv=None):
    out = {}
    for T in groups:
        T = np.asarray(T); n = len(T); hs = H2(T); d = np.arange(n)
        invs = [g for g in range(1, n) if T[g, g] == 0]
        for m in range(1 << len(hs)):
            f = np.zeros((n, n), dtype=np.uint8)
            for i, h in enumerate(hs):
                if m >> i & 1: f ^= h
            if maxinv is not None and 1+2*sum(1 for g in invs if f[g, g] == 0) > maxinv: continue
            R = extend(T, f); out.setdefault(invariant(R), R)
    return list(out.values())

if __name__ == '__main__':
    import time, pickle, sys
    t = time.time(); L = [np.array([[0, 1], [1, 0]])]
    for k in range(2, 6):
        L = layer(L); print(2**k, len(L), 'time %.1f' % (time.time()-t), flush=True)
        pickle.dump(L, open('g%d.pkl' % 2**k, 'wb'))
    L = layer(L, 7); print('order 64 with <=7 involutions:', len(L), 'time %.1f' % (time.time()-t))
    pickle.dump(L, open('g64_inv7.pkl', 'wb'))
