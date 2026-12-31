"""Exact exit tests with integral inverse thresholds and arbitrary sequences of places."""
from itertools import product
from collections import Counter
from fractions import Fraction as Q
from math import sin, pi

def norm(num,den):
    a=num%den
    return min(a,den-a)

def kernel(n,num,den):
    x=norm(num,den)/den
    return abs(sin(pi*n*x)/(n*sin(pi*x))) if x else 1.

def test():
    stats=Counter()
    base=2**180
    for path in product((2,3,0),repeat=5):
        # Real t represented exactly by 2**(-t) = a/base.
        a=m=1
        probes=[]
        stages=[]
        for p in path:
            l=(base-1).bit_length()-a.bit_length()+1
            if a*(1<<(l-1))>=base:l-=1
            assert a*(1<<(l-1))<base<=a*(1<<l)
            d,n=(l-1)//10,(l-1)//4
            assert d>=4
            L=p**d if p else 1
            after=a*(L if p else 2**(d-3))
            stages.append((p,a,m,l,d,n,L,after))
            for x in (1,2,7):
                for delta in (-1,0,1):
                    num=(x*base//L+delta*(a-1))//m if p else (x*a+delta)//m
                    probes.append(num)
            a,m=after,m*L
            assert m<=a
        for num in probes:
            exits=0
            for p,a,m,l,d,n,L,after in stages:
                r=norm(m*num,base)
                if r<a or norm(m*L*num,base)>=after: continue
                exits+=1
                stats[p]+=1
                if p:
                    assert L*(4**n)*4*a<=base
                    assert (L*m*num+base//2)//base%L
                    assert kernel(4**n,L*m*num,base)>.6
                    assert kernel(L,m*num,base)<.5
                else:
                    assert base<=r*(2**l)<=2**(d-2)*base
            if norm(num,base)>=1 and norm(m*L*num,base)<after:
                assert exits
            stats["probes"]+=1
        stats["paths"]+=1
    return stats

if __name__=="__main__":
    print(test())
