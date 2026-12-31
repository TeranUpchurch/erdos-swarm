"""Exhaust normalized integer potentials and test flow identities numerically."""
from itertools import product
from math import exp,log,hypot,sqrt
from check_interval_fold import smooth
from collections import Counter

def maxima(n,S):
    best=-1
    opt=[]
    # f(0)=min f=0 by translating. Every value is at most the directed diameter.
    seen={0}
    diam=0
    while len(seen)<n:
        seen={(x+s)%n for x in seen for s in S}
        diam+=1
    def visit(f):
        nonlocal best,opt
        j=len(f)
        if j==n:
            val=n*sum(t*t for t in f)-sum(f)**2
            if val>best:
                best,opt=val,[]
            if val==best:
                opt.append(f)
            return
        lo=max([0]+[f[(j+s)%n]-1 for s in S if (j+s)%n<j])
        hi=min([diam]+[f[(j-s)%n]+1 for s in S if (j-s)%n<j])
        for t in range(lo,hi+1):
            visit(f+(t,))
    visit((0,))
    return best,opt

def test(f,S,stats):
    n=len(f)
    G=range(n)
    h=[t-sum(f)/n for t in f]
    edges=[(x,(x+s)%n) for x in G for s in S if f[(x+s)%n]==f[x]+1]
    ins=[[i for i,j in edges if j==x] for x in G]
    outs=[[j for i,j in edges if i==x] for x in G]
    v=[0.]*n
    for _ in range(2000):
        for x in G:
            a=sum(exp(-v[i]) for i in ins[x])
            b=sum(exp(v[i]) for i in outs[x])
            z=hypot(h[x],2*sqrt(a*b))
            v[x]=log((z+h[x])/(2*a) if h[x]>=0 else 2*b/(z-h[x]))
        v=[t-v[0] for t in v]
        if all(abs(sum(exp(v[x]-v[i]) for i in ins[x])-sum(exp(v[i]-v[x]) for i in outs[x])-h[x])<1e-11 for x in G):
            break
    else:
        raise AssertionError('flow convergence')
    def w(x,s):
        return exp(v[(x+s)%n]-v[x]) if f[(x+s)%n]==f[x]+1 else 0.
    total=sum(w(x,s) for x in G for s in S)
    for s in S:
        if (2*s)%n in S:
            assert max(w(i,s) for i in G)<=.5+1e-9
    U=[s for s in S if (2*s)%n in S]
    for mask in range(1,1<<len(U)):
        C=[s for i,s in enumerate(U) if mask>>i&1]
        if all((s+t)%n in S for s,t in product(C,repeat=2)):
            assert max(sum(w(i,s) for s in C) for i in G)<=len(C)/(len(C)+1)+1e-9
            stats["cliques"]+=1
    assert abs(total-sum(t*t for t in h))<1e-8
    miss=sum(w(x,s)*w(x,t) for x in G for s in S for t in S if f[(x+s+t)%n]!=f[x]+2)
    assert miss<=total+1e-8
    stats['potentials']+=1
    for d in G:
        for j in range(1,max(f)+1):
            if not any(f[(x+d)%n]-f[x]==j for x in G):continue
            if not any(sum(word)%n==d for word in product(S,repeat=j)):continue
            A=[exp(v[(x+d)%n]-v[x]) if f[(x+d)%n]-f[x]==j else 0. for x in G]
            lhs=cost=0
            for x in G:
                lap=sum(w(x,s)*(A[(x+s)%n]-A[x])+w((x-s)%n,s)*(A[(x-s)%n]-A[x]) for s in S)
                assert lap+j*A[x]>=-1e-8
                stats["local"]+=1
                if A[x]:
                    rhs=0
                    for s in S:
                        incoming=w((x-s)%n,s)
                        if incoming:
                            assert A[(x-s)%n]>0
                            rhs+=incoming*(A[x]-A[(x-s)%n])**2/A[(x-s)%n]
                        else:
                            rhs+=A[x]*w((x+d-s)%n,s)
                    assert abs(lap+j*A[x]-rhs)<1e-8
                for s in S:
                    p,q=w(x,s),w((x+d)%n,s)
                    lhs+=(sqrt(A[(x+s)%n]*q)-sqrt(A[x]*p))**2
                    if A[x]:
                        assert not q or p
                        if p:
                            cost+=A[x]*(p-q)**2/p
            assert abs(lhs-j*sum(A))<1e-8
            assert cost<=lhs+1e-8
            stats[j]+=1

if __name__=='__main__':
    stats=Counter()
    for n in (4,8,16):
        for S in (set(smooth(n))-{n}, {0}|{2**i for i in range(n.bit_length()-1)}):
            best,opt=maxima(n,S)
            print(n,len(S),best,len(opt),flush=True)
            for f in opt:
                test(f,S,stats)
    print(stats)
