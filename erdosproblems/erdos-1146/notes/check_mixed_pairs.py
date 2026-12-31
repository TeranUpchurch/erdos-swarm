"""Exact arithmetic and cut checks for the dyadic double cover."""
from collections import Counter
from fractions import Fraction as Q
from check_transport import pair
from check_projection import smooth


def check(n, S, X, nu, stats):
    d = n//2
    Y = {(x+s)%n for x in X for s in S}
    x,z = Q(len(X),n), 1-Q(len(Y),n)
    if not x*z:
        return
    eps = 1-x-z
    mu = eps/(x*z)
    A = {u%d:u for u in X if (u+d)%n not in X}
    B = {u%d:u for u in Y if (u+d)%n not in Y}
    assert not A.keys() & B.keys()
    adj = {b:set() for b in B}
    for a in A:
        for s in S:
            b = (a+s)%d
            if b in B:
                assert (A[a]+s)%n == B[b]
                adj[b].add(a)
                stats["edges"] += 1
    for bits in range(1<<len(A)):
        pos = {a for i,a in enumerate(A) if bits>>i & 1}
        a = Q(2*len(pos)-len(A),n)
        b = Q(2*sum(bool(N&pos) for N in adj.values())-len(B),n)
        q = Q(sum(bool(N&pos and N-pos) for N in adj.values()),n)
        assert (nu-mu)*x*z <= (1+nu*x)*q+nu*a*(b-q)
        stats["cuts"] += 1
        stats["split"] += bool(q)
        stats["strict"] += nu>mu
        if not q and nu>mu:
            assert a*b>0 and (nu-mu)*x*z <= nu*(1+nu*z)*a*a


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    stats = Counter()
    for k in range(4,101):
        d = 2**(k-1)
        S = smooth(k,k)
        assert {s%d for s in S if s+d in S} == {0,d//2,d//8}
        stats["orders"] += 1
    for k in [3,4]:
        n = 2**k
        for S in [smooth(k,k),{0,1,n//2},{0,1,3,n//2},{0,1,2,n//2,n//2+1}]:
            small = pair(n//2,{s%(n//2) for s in S})
            if not small:
                continue
            for mask in range(1,min(2**n,4096),2):
                check(n,S,{i for i in range(n) if mask>>i & 1},small[0],stats)
    print(dict(stats))
