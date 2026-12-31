"""Exact tests for joint inverse branches, collisions, and level averaging."""
from itertools import combinations
from math import gcd
from random import Random
from collections import Counter
from check_projection import smooth


def test(l,b,t,a,r,rng,stats):
    L,N=2**l,2**(b+l)
    U={rng.randrange(N) for _ in range(N//16)}
    Y=U.copy()
    S=smooth(l+b,l+b)
    steps={0}
    for _ in range(r):
        Y={(x+s)%N for x in Y for s in S}
        steps={(x+s)%L for x in steps for s in smooth(l,l)}
    p=Counter(x%L for x in U)
    q=Counter(x%L for x in Y)
    assert sum(q.values())-sum(p.values())==len(Y)-len(U)
    for s in S:
        assert all(p[x]<=q[(x+s)%L] for x in range(L))
    # Use a separate nontrivial quotient input so the branch check is not vacuous.
    V={rng.randrange(L) for _ in range(max(1,L//24))}
    big=V.copy()
    for _ in range(r):
        big={(x+s)%L for x in big for s in S}
    M={2**i*3**j for i in range(a,a+t) for j in range(a,a+t)}
    P={2**i*3**j for i in range(a+1) for j in range(a+1)}
    outer={2**i*3**j for i in range(t+2*a) for j in range(t+2*a)}
    assert max(M)<=2**b
    for m,n in combinations(M,2):
        g=gcd(m-n,L)
        counts=Counter(x%g for x in V)
        hits=sum((z+m*x)%L in V and (z+n*x)%L in V for x in range(L) for z in range(L))
        assert hits==g*sum(v*v for v in counts.values())
        stats["collisions"]+=1
    gain=0
    for z in range(L):
        B={x for x in range(L) if any((z+m*x)%L in V for m in M)}
        rhs={(p*x+s)%L for x in B for p in P for s in steps}
        image={y for y in range(L) if any(q*y%L in rhs for q in P)}
        extra={y for y in range(L) if any((z+m*y)%L in big-V for m in M)
               or any((z+m*y)%L in big for m in outer-M)}
        assert image-B<=extra
        gain+=len(image-B)
        stats["destinations"]+=len(image)
        stats["nonunit"]+=sum(2*y%L in rhs and y not in B for y in range(L)) if a else 0
    assert gain<=L*(len(M)*len(big-V)+len(outer-M)*len(big))
    stats["cases"]+=1


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    rng=Random(1146)
    stats=Counter()
    for l in (4,5,6):
        for b,t,a,r in [(3,2,0,1),(6,2,1,1),(6,2,1,2),(8,3,1,1)]:
            test(l,b,t,a,r,rng,stats)
    print(dict(stats))
