"""Finite distribution and slice bounds. Desktop Codex 2027-01-01."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from check_clique_interval import S

# Bits indexed by nonzero displacement. Repeat constant strings three times.
states = [(b,t) for b in product((0,1),repeat=3) for t in (0,1)
          for _ in range(3 if sum(b) in (0,3) else 1)]
assert len(states) == 24


def win(R,T,b,t):
    rows = [[b[(y-x)%4-1] for y in T] for x in R]
    if any(all(row) for row in rows):
        return 1
    if any(not any(col) for col in zip(*rows)):
        return 0
    return t


def record(a):
    l,h = min(a),max(a)
    if h-l < 2:
        return ()
    assert h-l==2
    R = [j for j,v in enumerate(a) if v==l]
    T = [j for j,v in enumerate(a) if v==h]
    r,s = len(R),len(T)
    counts = tuple(sum((y-x)%4==i for x in R for y in T) for i in (1,2,3))
    Z = tuple((r+s)*win(R,T,b,t)-r for b,t in states)
    assert sum(Z)==0
    return r,s,counts,Z


def visit(f, stats):
    j = len(f)
    if j == 16:
        stats[tuple(sorted(record(f[i::4]) for i in range(4)))] += 1
        return
    lo = max([0]+[f[(j+s)%16]-1 for s in S if (j+s)%16<j])
    hi = min([3]+[f[(j-s)%16]+1 for s in S if (j-s)%16<j])
    for x in range(lo,hi+1):
        visit(f+(x,),stats)


def need(pattern):
    active = list(filter(bool,pattern))
    cost = sum(F(8*r*s,r+s)-min(r*(4-p)+p*s for p in range(r,5-s))
               for r,s,c,Z in active)
    counts = tuple(sum(c[i] for r,s,c,Z in active) for i in range(3))
    penalty = F(sum(sum(Z[i] for r,s,c,Z in active)**2 for i in range(24)),96)
    return counts,(penalty+cost)/8


if __name__ == '__main__':
    stats = Counter()
    visit((0,),stats)
    print(sum(stats.values()),len(stats))
    needs = [need(p) for p in stats]
    for (a,b,c),value in needs:
        assert value <= F(19,288)*(a+b)+F(3,32)*c
        assert value <= F(1,16)*a+F(3,32)*(b+c)
        assert value <= F(1,16)*b+F(3,32)*(a+c)
    for i in range(3):
        print(max(((v-F(3,32)*(sum(c)-c[i]))/c[i],c) for c,v in needs if c[i]))
    print(max(((v-F(3,32)*c[2])/(c[0]+c[1]),c) for c,v in needs if c[0]+c[1]))
