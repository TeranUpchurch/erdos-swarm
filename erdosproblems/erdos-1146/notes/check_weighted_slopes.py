"""Integer checks for the exponent enlargement and joint inverse branches."""
from itertools import product
from collections import Counter
from math import prod
from check_projection import smooth


def test(H,primes,stats):
    l=H.bit_length()
    K=3
    ball={v for v in product(range(-K,K+1),repeat=len(primes)) if sum(map(abs,v))<=K}
    radius=2*l
    shifts={z for z in product(range(-radius,radius+1),repeat=len(primes))
            if sum(map(abs,z))<=radius}
    outer={tuple(a+b for a,b in zip(v,z)) for v in ball for z in shifts}
    assert len(outer)==sum(sum(map(abs,v))<=K+radius
                           for v in product(range(-K-radius,K+radius+1),repeat=len(primes)))
    # Use the actual valuation vectors of 1,...,H rather than the larger test ball.
    def decompose(n):
        v=[]
        for p in [2,3]+primes:
            e=0
            while n%p==0:
                n//=p
                e+=1
            v.append(e)
        assert n==1
        return v
    fact={p:decompose(p) for p in range(1,H+1)}
    for v in ball:
        u=prod(p**(a+K+l) for p,a in zip(primes,v))
        m=6**l*u
        for p in fact:
            assert m%p==0
            for q in fact:
                vec=tuple(a+x-y for a,x,y in zip(v,fact[q][2:],fact[p][2:]))
                assert vec in outer
                adj=prod(p0**(a+K+l) for p0,a in zip(primes,vec))
                assert m//p*q==adj*2**(l+fact[q][0]-fact[p][0])*3**(l+fact[q][1]-fact[p][1])
                stats["ratios"]+=1
    L=32
    for p in fact:
        for q in fact:
            for s in smooth(5,5):
                m=6**l*prod(p0**l for p0 in primes)
                v=m//p
                parts=[]
                while v%3==0:
                    v//=3
                for i in range(v.bit_length()):
                    if v>>i&1:
                        parts.append((m//p//v)*2**i*s)
                assert sum(parts)==m//p*s
                assert all(a<=m*L for a in parts)
                for x in range(L):
                    for y in range(L):
                        if (q*y-p*x-s)%L==0:
                            assert (m//p*q*y-m*x-sum(parts))%L==0
                            stats["branches"]+=1


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    stats=Counter()
    for args in [(5,[5]),(8,[5,7]),(11,[5,7,11])]:
        test(*args,stats)
    print(dict(stats))
