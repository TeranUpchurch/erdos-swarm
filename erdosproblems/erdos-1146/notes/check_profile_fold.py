"""Exact finite profiles and simultaneous projected threshold tests."""
from fractions import Fraction as F
from functools import lru_cache
from collections import Counter
from check_projection import smooth


@lru_cache(None)
def steps(n):
    return smooth(n.bit_length()-1,n.bit_length()-1)


@lru_cache(None)
def ball(n,m):
    if not m:
        return {0}
    return {(x+s)%n for x in ball(n,m-1) for s in steps(n)}


@lru_cache(None)
def profile(q,t):
    costs=[]
    for mask in range(1<<q):
        P={i for i in range(q) if mask>>i&1}
        y=len({(s-i)%q for i in P for s in ball(q,t)})
        costs.append((len(P),q-y))
    return costs


def check(n,L,m,stats):
    q=n//L
    b=[max(min(p,r) for p,r in profile(q,t)) for t in range(m+1)]
    g=[min(q-p-min(r,z) for p,r in profile(q,m) if p<=z) for z in b]
    assert all(g[i]<=g[i+1] for i in range(m))
    proj=[{x%L for x in ball(n,m-t)} for t in range(m+1)]
    deficits=[]
    for U in proj:
        largest=0
        for mask in range(1<<L):
            B={i for i in range(L) if mask>>i&1}
            if all((i+j+1)%L not in U for i in B for j in B):
                largest=max(largest,len(B))
        deficits.append(L-2*largest)
    rhs=sum((v-(g[t-1] if t else 0))*deficits[t] for t,v in enumerate(g))
    for mask in range(1<<n):
        A=[i for i in range(n) if mask>>i&1]
        if any((x+y+1)%n in ball(n,m) for x in A for y in A):
            continue
        p=Counter(x%L for x in A)
        cost=0
        for t,z in enumerate(b):
            high={i for i in range(L) if p[i]>z}
            assert all((i+j+1)%L not in proj[t] for i in high for j in high)
            cost+=(g[t]-(g[t-1] if t else 0))*(L-2*len(high))
            stats["thresholds"]+=1
        assert n-2*len(A)>=cost>=rhs
        stats["sets"]+=1
    stats["cases"]+=1


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    stats=Counter()
    for n in (4,8,16):
        for L in (2,4,8):
            if L<n:
                for m in range(1,5):
                    check(n,L,m,stats)
    print(dict(stats))
