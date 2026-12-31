"""Exact checks for eightfold lifts, tail accounting and frequency detection."""
from fractions import Fraction as Q
from random import Random
from collections import Counter


def shifts(N,b):
    a = 1
    p = []
    while 3**b*a <= N:
        p.append(a)
        a *= 9
    return p


def check(m,b,rng,stats):
    N = 8*m
    p = shifts(N,b)
    if len(p)<2:
        return
    T = {(x-1)//8 for x in p}
    for a in range(1,N):
        assert 27*max(min(a*x%N,-a*x%N) for x in p)>=N
        stats["frequencies"] += 1
    for _ in range(10):
        A = {rng.randrange(m) for _ in range(rng.randint(1,m))}
        B = {(a+t)%m for a in A for t in T}
        U = {8*a+i for a in A for i in range(8)}
        V = U | {(u+s)%N for u in U for s in p}
        assert len(V)-len(U) <= 9*(len(B)-len(A))
        stats["lifts"] += 1
    f = [N]*N
    f[0] = 0
    queue = [0]
    for a in queue:
        for s in p:
            if f[(a+s)%N]==N:
                f[(a+s)%N] = f[a]+1
                queue.append((a+s)%N)
    for j,s in enumerate(p):
        g = [max(0,f[a]-f[(a+s)%N]) for a in range(N)]
        for l in range(1,len(p)-j):
            L = 9**l
            q = [g[i*s%N] if g[i*s%N]>32*l else 0 for i in range(N)]
            run = sum(q[:L])
            for i in range(N):
                assert run <= 2*max(0,f[i*s%N]-f[(i+L)*s%N])
                run += q[(i+L)%N]-q[i]
                stats["intervals"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    rng,stats = Random(1146),Counter()
    for k in range(1,14):
        for b in [0,1]:
            check(2**k,b,rng,stats)
    print(dict(stats))
