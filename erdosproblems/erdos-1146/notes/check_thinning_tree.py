"""Exact accounting for thinning the labels and for fluctuation of child gains."""
from fractions import Fraction as Q
from collections import Counter
from itertools import product
from check_interval_fold import smooth

def split(f):
    d=len(f)//2
    return tuple(map(min,f[:d],f[d:])),tuple(map(max,f[:d],f[d:]))

def env(g,T):
    return tuple(max(g[(x+s)%len(g)] for s in T) for x in range(len(g)))

def test(f,T,mode,stats):
    n=len(f)
    z=env(f,T)
    b=Q(sum(z)-sum(f),n)
    if n==1:
        return b,Q(),Q(),Q()
    d=n//2
    lo,hi=split(f)
    comp=Q(sum(split(z)[0])-sum(env(lo,T)),n)
    assert comp>=0 and split(z)[1]==env(hi,T)
    kids=[]
    lost=0
    for g in (lo,hi):
        if mode=='cut':
            U={s for s in T if s<=d}
        elif mode=='adapt':
            U={s for s in T if not s or any(g[(x+s)%d]>g[x] for x in range(d))}
        else:
            U=T
        old,new=env(g,T),env(g,U)
        assert all(x-y in (0,1) for x,y in zip(old,new))
        lost+=sum(old)-sum(new)
        kids.append(test(g,U,mode,stats))
    removed=Q(lost,n)
    mid=(kids[0][0]+kids[1][0])/2
    gap=(kids[1][0]-kids[0][0])/2
    assert mid+comp+removed==b
    stats['nodes']+=1
    stats['competitions']+=int(n*comp)
    stats['removed']+=lost
    stats['unequal']+=bool(gap)
    C=comp+sum(x[1] for x in kids)/2
    L=removed+sum(x[2] for x in kids)/2
    J=gap**2+sum(x[3] for x in kids)/2
    assert C+L==b and J<=2*b-b*b
    return b,C,L,J

if __name__=='__main__':
    for mode in ('cut','adapt','all'):
        stats=Counter()
        for S in ({0,1,2,4},smooth(8)):
            for tail in product(range(4),repeat=7):
                f=(0,)+tail
                if all(f[(x+s)%8]<=f[x]+1 for x in range(8) for s in S):
                    test(f,S,mode,stats)
        for n in (32,64,128):
            S=smooth(n)
            for a in (1,3,7):
                f=tuple(int(i%(n//2)<a) for i in range(n))
                test(f,S,mode,stats)
        print(mode,stats)
