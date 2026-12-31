"""Exact one-node and adaptive whole-group comparator checks."""
from check_tight_flow import maxima,smooth
from fractions import Fraction as Q
from collections import Counter
from functools import cache

def rotate(g,r):return g[r:]+g[:r]
def envelope(g,T):return tuple(map(max,zip(*(rotate(g,t) for t in T))))
def energy(g,s):return sum((x-y)**2 for x,y in zip(g,rotate(g,s)))
def variance(g):return len(g)*sum(x*x for x in g)-sum(g)**2
def gain(g,T):return sum(envelope(g,T))-sum(g)

def choices(g,T):
    n=len(g)
    m=envelope(g,T)
    b=sum(m)-sum(g)
    for r in range(1,n):
        h0=rotate(g,r)
        dif=[x-y for x,y in zip(g,h0)]
        for t in range(min(dif)+1,max(dif)):
            h=tuple(v+t for v in h0)
            l=tuple(map(min,g,h))
            u=tuple(map(max,g,h))
            A=[x-z for x,z in zip(g,l)]
            B=[y-z for y,z in zip(h,l)]
            loss=sum(A)*sum(B)
            assert 2*variance(g)-variance(l)-variance(u)==2*loss
            bl,bu=gain(l,T),gain(u,T)
            c=2*b-bl-bu
            assert c==sum(map(min,m,envelope(h,T)))-sum(envelope(l,T))>=0
            for s in range(n):
                cross=sum(a*y+d*x for a,d,x,y in zip(A,B,rotate(A,s),rotate(B,s)))
                assert 2*energy(g,s)-energy(l,s)-energy(u,s)==2*cross
            # Bellman cost Phi(b)=3b-b^2 for normalized b.
            score=3*n*c-2*b*b+bl*bl+bu*bu
            assert 2*score>=2*n*c+(bu-bl)**2
            yield Q(score,2*loss),r,t,l,u

def test(n,S):
    T=tuple(sorted(S))
    _,opt=maxima(n,S)
    stats=Counter()
    @cache
    def visit(g,depth):
        stats['functions']+=1
        if not max(g):return Q(0),Q(0)
        if not depth:
            b=gain(g,T)
            return variance(g),3*n*b-b*b
        options=list(choices(g,T))
        stats['choices']+=len(options)
        best,r,t,l,u=max(options)
        stats['biased']+=int(t!=0)
        stats['zero']+=int(best==0)
        v,p=Q(),Q()
        for w in (l,u):
            z=tuple(i-min(w) for i in w)
            a,b=visit(z,depth-1)
            v+=a/2
            p+=b/2
        loss=variance(g)-Q(variance(l)+variance(u),2)
        v+=loss
        p+=best*loss
        b=gain(g,T)
        assert v==variance(g) and p==3*n*b-b*b
        return v,p
    for f in opt:visit(f,4)
    print(n,len(T),stats,flush=True)
if __name__=='__main__':
    for k in (2,3,4):
        n=1<<k
        for S in (smooth(n)-{n},{0}|{1<<i for i in range(k)}):test(n,S)
