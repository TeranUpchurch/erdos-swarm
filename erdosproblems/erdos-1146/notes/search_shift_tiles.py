"""Exhaust all four-element subsets of the smooth shifts for new translations."""
from itertools import combinations,permutations
from collections import Counter
from functools import cache
from math import comb
import sys

def search(k):
    n=1<<k
    S={0}
    for a in range(k):
        s=1<<a
        while s<n:
            S.add(s)
            s*=3
    mask=(1<<n)-1
    base=sum(1<<s for s in S)
    @cache
    def possible(d):
        d%=n
        return ((base<<d)|(base>>(n-d)))&mask&~base
    hist=Counter()
    best=(-1,)
    novel=(-1,)
    nonperiodic=(-1,)
    above=(-1,)
    half=possible(n//2)
    quarter=half|possible(n//4)|possible(-n//4)
    for a,b,c,d in combinations(sorted(S),4):
        # For a shift outside S, a witnessing permutation has no fixed point.
        ab,ac,ad=possible(a-b),possible(a-c),possible(a-d)
        ba,bc,bd=possible(b-a),possible(b-c),possible(b-d)
        ca,cb,cd=possible(c-a),possible(c-b),possible(c-d)
        da,db,dc=possible(d-a),possible(d-b),possible(d-c)
        pairs=(ab&ba&cd&dc)|(ac&ca&bd&db)|(ad&da&bc&cb)
        cycles=(ab&bc&cd&da)|(ab&bd&dc&ca)|(ac&cb&bd&da)|(ac&cd&db&ba)|(ad&db&bc&ca)|(ad&dc&cb&ba)
        count=(pairs|cycles).bit_count()
        strict=(cycles&~pairs).bit_count()
        hist[count,strict]+=1
        best=max(best,(count,(a,b,c,d),pairs|cycles))
        novel=max(novel,(strict,(a,b,c,d),cycles&~pairs))
        H=(a,b,c,d)
        periodic=c-a==n//2 and d-b==n//2
        P=quarter if periodic and b-a==n//4 else half if periodic else 0
        assert P&~(pairs|cycles)==0
        B=(pairs|cycles)&~P
        above=max(above,(B.bit_count(),H,B))
        if not periodic:nonperiodic=max(nonperiodic,(count,H,B))
    assert sum(hist.values())==comb(len(S),4)
    for name,(v,H,B) in [('most',best),('cycle-only',novel),('aperiodic',nonperiodic),('extra',above)]:
        direct=set()
        for perm in permutations(H):
            direct.update(set.intersection(*[{(s+x-y)%n for s in S} for x,y in zip(H,perm)])-S)
        if name in ('most','aperiodic'):assert sum(1<<s for s in direct)==B
        print(k,name,v,H,[s for s in sorted(direct) if B>>s&1],flush=True)
    print(k,'tiles',sum(hist.values()),'with extra cyclic labels',sum(v for (i,j),v in hist.items() if j),flush=True)

if __name__=='__main__':
    for k in map(int,sys.argv[1:]):search(k)
