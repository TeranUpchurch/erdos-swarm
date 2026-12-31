"""Exact checks of product moments, shared thresholds, and branch containment."""
from itertools import product
from fractions import Fraction as Q
from math import gcd

def check(L, labels, n):
    G = range(L)
    f = [2 + ((x*x+3*x+1) % 5) for x in G]
    corr = [Q(sum(f[x]*f[(x+z)%L] for x in G), L) for z in G]
    offsets = list(product(G, repeat=n))
    values = []
    for u in offsets:
        row = [1]*L
        for i in u:
            row = [v*f[(x+i)%L] for x,v in enumerate(row)]
        values.append(row)
    for m,a in product(labels,repeat=2):
        for independent in (False, True):
            stride = gcd(L,m,a) if independent else gcd(L,m-a)
            rhs = sum(c**n for c in corr[::stride]) / (L//stride)
            total = 0
            for row in values:
                for z in G:
                    left = [row[(z+m*x)%L] for x in G]
                    right = [row[(z+a*x)%L] for x in G]
                    total += (sum(left)*sum(right) if independent else
                              L*sum(v*w for v,w in zip(left,right)))
            assert Q(total,L**(n+3)) == rhs
    pairs = [(p,q) for p in (1,2) for q in (1,2,3)]
    outer = {m*q//p for m in labels for p,q in pairs}
    shifts = [0,1,3]
    D = max(Q(f[x], f[(x+s*m//p)%L]) for x in G for s in shifts
            for p,q in pairs for m in labels)**n
    edges = {(x,y) for x,y in product(G,repeat=2)
             if any((q*y-p*x-s)%L==0 for p,q in pairs for s in shifts)}
    count = 0
    # z is absorbed into the tuple of offsets here.
    for row in values:
        w = [max(row[m*x%L] for m in labels) for x in G]
        up = [D*max(row[m*x%L] for m in outer) for x in G]
        assert all(w[x]<=up[y] for x,y in edges)
        # Integrate the actual union gain over shared thresholds.
        prev = gain = 0
        for t in sorted(set(w)):
            a = {x for x in G if w[x]>=t}
            gain += (t-prev)*len({y for x,y in edges if x in a}-a)
            prev = t
        assert gain <= sum(up)-sum(w)
        count += len(edges)
    return 2*len(labels)**2, count

if __name__ == "__main__":
    print([check(*case) for case in [(8,(2,4,6),3),(16,(2,4,8,12),2)]])
