"""Exhaustive tests for mandatory groups on small cyclic minimizing pairs."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from check_transport import pair
from check_prefix import layers


def check(n, S, X, mu, stats):
    L = layers(n, X, S)
    x, eps = Q(len(X), n), Q(len(L[1]), n)
    R, Rp = 1+mu*(1-x-eps), 1+mu*x
    c = (R+mu*eps)/Rp
    T = {s for s in S-{0} if 2*s % n in S}
    for size in (1,2,3):
        for H in combinations(T,size):
            if any((s+t)%n not in S for s in H for t in H):
                continue
            other = S-set(H)
            avoid = X
            prev = None
            for level in L[1:]:
                avoid = {(a+s)%n for a in avoid for s in other}
                b = Q(len(level-avoid),n)
                if prev is not None:
                    assert b <= c*prev
                    assert Rp*b <= R*prev+mu*b*prev
                    stats[size] += 1
                    if b:
                        stats["positive"] += 1
                prev = b


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    stats = Counter()
    for n in range(5,12):
        for mask in range(1 << (n-2)):
            S = {0,1} | {i+2 for i in range(n-2) if mask >> i & 1}
            result = pair(n,S)
            if result:
                mu,X = result
                check(n,S,X,mu,stats)
    print(dict(stats))
