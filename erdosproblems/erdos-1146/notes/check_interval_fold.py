"""Verify local lifting and additive interval bounds, including nondivisor orders."""
from functools import cache
from collections import Counter

@cache
def smooth(L):
    values={0}
    x=1
    while x<=L:
        y=x
        while y<=L:
            values.add(y)
            y*=3
        x*=2
    return values

@cache
def sums(L,r):
    if not r:
        return {0}
    return {s+x for s in smooth(L) for x in sums(L,r-1)}

@cache
def allowed(L,r):
    return {x%L for x in sums(L,r)}

def independent(L,r):
    T=allowed(L,r)
    adj=[sum(1<<((s-1-i)%L) for s in T) for i in range(L)]
    def visit(A,rest):
        yield A
        while rest:
            v=rest&-rest
            rest^=v
            yield from visit(A|v,rest&~adj[v.bit_length()-1])
    yield from visit(0,sum(1<<i for i in range(L) if not adj[i]>>i&1))

@cache
def alpha(L):
    return max(a.bit_count() for a in independent(L,1))

def check(n,r):
    C=Counter()
    endpoints=sorted(x for x in sums(n,r) if x<=n)
    target=allowed(n,2*r+1)
    for b in endpoints:
        for a in endpoints:
            if a>=b:
                continue
            L=b-a
            for v in range(1,2*L):
                if v%L in allowed(L,1):
                    assert (2*a+v)%n in target
                    C["edges"]+=1
            C["intervals"]+=1
            C["nondivisor"]+=int(n%L!=0)
            if n<=32:
                for A in independent(n,2*r+1):
                    assert ((A>>a)&((1<<L)-1)).bit_count()<=alpha(L)
                    C["restrictions"]+=1
    return C

def deeper(n):
    C=Counter()
    for L in range(1,n):
        for m in (2,3):
            for a in range(n-L+1):
                t=next(i for i in range(n) if all((2*a+j*L)%n in allowed(n,i)
                                                 for j in range(1-m,2)))
                for u in range(1,2*L):
                    if u%L in allowed(L,m):
                        assert (u+2*a)%n in allowed(n,m+t)
                        C["deeper"]+=1
    return C

if __name__=='__main__':
    print(sum((check(n,r) for n in (8,16,32,64,127,256) for r in (1,2)),Counter()))
    print(sum((deeper(n) for n in range(2,33)),Counter()))
