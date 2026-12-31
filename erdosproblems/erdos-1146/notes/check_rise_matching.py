"""Check optimal simultaneous vertical vacancies by exhaustive matching masks."""
from collections import Counter
from itertools import product
from functools import cache
from check_thinning_tree import split
from check_interval_fold import smooth

@cache
def masks(g,T):
    # Pairs of occupied source and target masks. Keep the source mask distinct
    # until all sources have been traversed.
    n=len(g)
    states={(0,0)}
    for x,v in enumerate(g):
        choices={(x+s)%n for s in T if g[(x+s)%n]==v+1}
        states|={(a|1<<x,b|1<<y) for a,b in states for y in choices if not b>>y&1}
    m=max(a.bit_count() for a,b in states)
    best=[(a,b) for a,b in states if a.bit_count()==m]
    return m,{a for a,b in best},{b for a,b in best}

def check(g,T):
    lo,hi=split(g)
    mixed=sum(1<<i for i,v in enumerate(lo) if v!=hi[i])
    M=masks(g,T)[0]
    stats=Counter()
    for U,V in [(T,T),(tuple(s for s in T if s<=len(lo)),T),
                (T,tuple(s for s in T if s%2==0))]:
        a,left,_=masks(lo,U)
        b,_,right=masks(hi,V)
        free=max((mixed&~(x|y)).bit_count() for x,y in product(left,right))
        assert M>=a+b+free,(g,T,U,V)
        stats['cases']+=1
        stats['extra']+=M-a-b-free
        stats['vertical']+=free
        stats['covered_mixed']+=bool(mixed and M==a+b)
    return stats

if __name__=='__main__':
    for T in [(0,1,2,4),tuple(sorted(smooth(8)))]:
        stats=Counter()
        for tail in product(range(4),repeat=7):
            g=(0,)+tail
            if all(g[(x+s)%8]<=v+1 for x,v in enumerate(g) for s in T):
                stats.update(check(g,T))
        print(T,stats)
