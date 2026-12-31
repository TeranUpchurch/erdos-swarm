"""Finite checks for trace dimensions and random-translate coarea."""
from itertools import combinations, product
from math import comb

def vc(rows, n):
    for d in range(n+1):
        if not any(len({r & mask for r in rows}) == 2**d
                   for mask in (sum(1<<i for i in a) for a in combinations(range(n),d))):
            return d-1
    return n

def check(n, shifts, f):
    G = range(n)
    assert all(f[(x+s)%n]-f[x] <= 1 for x in G for s in shifts)
    steps = set(shifts) | {-s for s in shifts} | {0}
    levels = [1<<i for i in range(max(f).bit_length())]
    families = [{sum(1<<x for x in G if f[x]-f[(x+s)%n]>=t) for s in shifts}
                for t in levels]
    dims = [vc(rows,n) for rows in families]
    count = 0
    for offsets in product(G,repeat=3):
        g = [sum(f[(x+u)%n] for u in offsets) for x in G]
        cost = 0
        for x in G:
            sample = [(x+u)%n for u in offsets]
            upper = len(offsets)
            for t,rows,d in zip(levels,families,dims):
                traces = {tuple((r>>i)&1 for i in sample) for r in rows}
                assert len(traces)<=sum(comb(3,j) for j in range(d+1))
                upper += 2*t*max(map(sum,traces))
            diff = max(g[x]-g[(x+s)%n] for s in steps)
            assert diff<=upper
            cost += diff
        gain = 0
        for a in range(min(g),max(g)):
            sub = {x for x in G if g[x]<=a}
            gain += len({(x+s)%n for x in sub for s in steps}-sub)
        assert gain == cost
        count += 1
    return dims,count

if __name__=='__main__':
    for L in (8,16):
        print(check(L,[0,1,2,4], [i.bit_count() for i in range(L)]))
        print(check(L,[0,1,2,3,4,6,8,9,12],[int(i%3==0) for i in range(L)]))
