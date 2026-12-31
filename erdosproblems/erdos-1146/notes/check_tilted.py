"""Exact tests of the minimum correction and cyclic slope allowance."""
from collections import Counter
from random import Random
from check_projection import smooth


def check(k,stats,rng):
    N = 2**k
    S = sorted(smooth(k,k)-{0})
    # Integer units of 1/N. Relax directed upper bounds to a fixed point.
    f = [rng.randrange(N*4) for i in range(N)]
    f[0] = 0
    while True:
        g = [min([f[x]]+[f[(x-s)%N]+N+s for s in S]) for x in range(N)]
        if g==f:
            break
        f = g
    for d in range(1,k):
        L = 2**d
        for m in S:
            u = m*L
            if 2*u>N:
                continue
            h = [min(f[(x+a*u)%N]+a*(N//2) for a in range(4*k+1)) for x in range(N)]
            assert all(h[x]<=h[(x+u)%N]+N//2 for x in range(N))
            stats["corrections"] += sum(a>b for a,b in zip(f,h))
            for w in range(min(12,N)):
                g = [h[(w+i*m)%N]+i*(N//(2*L)) for i in range(L)]
                for s in S:
                    if s>L:
                        break
                    for i in range(L):
                        assert g[(i+s)%L]-g[i] <= N+s*(N//L)
                        stats["bounds"] += 1
                        stats["wrap"] += i+s>=L


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    stats = Counter()
    rng = Random(1146)
    for k in range(3,10):
        check(k,stats,rng)
    print(dict(stats))
