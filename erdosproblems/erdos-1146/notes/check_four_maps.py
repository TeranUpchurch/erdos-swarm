"""Equivariant four-site maps. Desktop Codex, 2027-01-02."""
from itertools import product

def repair(g,b):
    if b==1:
        return tuple(-v for v in repair(tuple(-x for x in g),0))
    lo,hi=min(g),max(g)
    A={i for i,v in enumerate(g) if v==lo}
    B={i for i,v in enumerate(g) if v==hi}
    r,s=len(A),len(B)
    if lo==hi: return g
    if b==0:
        T=B|{i^2 for i in B}
        if hi-lo==1 and s>=2: T=set(range(4))
        return tuple(hi-1+int(i in T) for i in range(4))
    if hi-lo==1: return g
    def up(x,y): return ((y-x)%4==1)==(b==2)
    def pair(T): return len(T)==2 and min(T)^2 in T
    if (r,s)==(1,1): take= B if up(next(iter(A)),next(iter(B))) else A
    elif r==s: take=set()
    elif r>s:
        take=A if r==3 or pair(A) else {x for x in A if not up(x,next(iter(B)))}
    else:
        take=B if s==3 or pair(B) else {y for y in B if up(next(iter(A)),y)}
    return tuple(g[i] if i in take else lo+1 for i in range(4))

def check():
    for g in product(range(3),repeat=4):
        u=[repair(g,b) for b in range(4)]
        assert sum(map(sum,u))==4*sum(g),(g,u)
        for b,z in enumerate(u):
            assert max(z)-min(z)<=1
            assert repair(g[1:]+g[:1],b)==z[1:]+z[:1]
            assert repair(tuple(x+1 for x in g),b)==tuple(x+1 for x in z)
            for i in range(4):
                h=list(g);h[i]+=1
                if max(h)-min(h)<=2:
                    w=repair(tuple(h),b)
                    assert all(x<=y for x,y in zip(z,w)),(g,b,z,h,w)

if __name__=='__main__':
    from fractions import Fraction as F
    from collections import Counter
    from check_price_equality import leaders,check as classify
    check()
    stats=Counter()
    for E in leaders():
        l,u=classify(E)
        A={x for x,y in E}
        B={y for x,y in E}
        g=[int(x in B)-int(x in A) for x in range(32)]
        out=[sum((list(repair(tuple(g[i::8]),b)) for i in range(8)),[]) for b in range(4)]
        V=F(sum(32*sum(x*x for x in z)-sum(z)**2 for z in out),4096)
        old=F(0)
        for i in range(8):
            r=g[i::8].count(-1)
            s=g[i::8].count(1)
            if r+s: old+=F(2*r*s,32*(r+s))
        assert V-old>=F(1,64)
        stats[l,u,V,old]+=1
    assert sum(stats.values())==10
    print(stats)
