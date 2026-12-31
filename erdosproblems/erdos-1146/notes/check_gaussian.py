"""Exact array and rounding tests from gaussian-converse.md."""
from collections import Counter
from fractions import Fraction as Q


def test(p,q,H,a,stats):
    N = 2**(2*H)
    F = 0
    for l in range(3*H):
        total = Q(0)
        count = 0
        for h in range(1,H+1):
            d = p**h
            t = a*q**l%d
            u = Q(min(t,d-t),d)
            count += 24*u>=1
            total += u*u
        assert total<=count
        F += count
    samples = []
    for h in range(1,H+1):
        d = p**h
        for l in range(H):
            t = a*q**l%d
            r = (2*N*t+d)//(2*d)
            assert 0<r<N and 2*abs(r*d-N*t)<=d
            samples.append(r)
    for i in range(2*H+1):
        s = p**i
        while s<=N:
            assert sum(min(s*r%N,-s*r%N)**2 for r in samples)<=4*N*N*F
            s *= q
            stats["shifts"] += 1
    stats["samples"] += len(samples)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    stats = Counter()
    for p,q in ((2,3),(3,2)):
        for H in range(1,17):
            for a in (1,1+p,1+p**3,p**H-1):
                test(p,q,H,a,stats)
    print(dict(stats))
