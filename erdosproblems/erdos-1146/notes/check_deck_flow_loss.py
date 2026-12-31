"""Integer checks of deck-flow-loss.md. Desktop Codex 2026-12-31."""
from check_flat_support import transport, maxima, smooth
from collections import Counter


def check(n, S, stats):
    d = n//2
    V, fs = maxima(n, S)
    Q, _ = maxima(d, {s % d for s in S})
    for f in fs:
        H = [n*x-sum(f) for x in f]
        E, W = transport(f, [d]+sorted(S-{d,0}), H)
        vertical = [e for e,s in E.items() if s == d]
        b = len(vertical)
        mass = sum(W[e] for e in vertical)
        arcs = [(x,y,int(s == d)) for (x,y),s in E.items()]
        arcs += [(y,x,-c) for x,y,c in arcs if W[x,y]]
        v = [0]*n
        for _ in range(n):
            for x,y,c in arcs:
                v[y] = max(v[y],v[x]+c)
        assert all(v[y] >= v[x]+c for x,y,c in arcs)
        assert sum(a*z for a,z in zip(H,v)) == mass
        loss = b*b-V+4*Q
        if b:
            for mask in range(1 << n):
                A = {x for x in range(n) if mask >> x & 1}
                if any(x in A and y not in A for x,y in E):
                    continue
                r = sum(x not in A and y in A for x,y in vertical)
                if r:
                    cost = 2*sum(H[x] for x in A)
                    assert b*(n*r-cost) <= loss*r
                    stats['closed'] += 1
                    stats['partial'] += int(r < b)
        rmax = 0
        for i in range(1,max(v)+1):
            A = {x for x in range(n) if v[x] >= i}
            r = sum(x not in A and y in A for x,y in vertical)
            e = sum(f[x] == f[x+d] and ((x in A) != (x+d in A))
                    for x in range(d))
            cost = 2*sum(H[x] for x in A)
            assert cost >= r*(n-r)
            assert cost+loss >= n*r+2*r*(b-r)+e*(n-2*b-2*e)
            rmax = max(rmax,r)
            stats['cuts'] += 1
        assert loss >= n*b-2*mass+rmax*(b-rmax)
        stats['tested'] += 1
        stats['split'] += int(0 < rmax < b)
        stats['strict'] += int(n*b > 2*mass)


if __name__ == '__main__':
    counts = Counter()
    for n in (4,8,16):
        check(n, {0} | {s % n for s in smooth(n)}, counts)
    for mask in range(256):
        if mask & 170 and not mask & 17:
            check(8, {0,4} | {i for i in range(8) if mask >> i & 1}, counts)
    print(counts)
