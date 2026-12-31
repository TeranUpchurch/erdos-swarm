"""Counts of components under single-position changes, with a first-letter test."""
from collections import Counter
from fractions import Fraction as Q
from check_prefix import layers
from check_transport import pair


def count(words):
    left = set(words)
    total = 0
    while left:
        queue = [left.pop()]
        total += 1
        while queue:
            w = queue.pop()
            near = {u for u in left if sum(a != b for a,b in zip(u,w)) == 1}
            left -= near
            queue.extend(near)
    return total


def check(n,S,X,mu,stats):
    L = layers(n,X,S)
    eps = Q(len(L[1]),n)
    x = Q(len(X),n)
    c = (1+mu*(1-x))/(1+mu*x)
    words = {x:{()} for x in X}
    tests = [S, {min(S-{0})}, {s for s in S if s%2}, {s for s in S if s%3}]
    last = [len(L[1])]*len(tests)
    for j,level in enumerate(L[1:],1):
        words = {v:{w+(s,) for s in S for w in words.get((v-s)%n,())}
                 for v in level}
        for i,H in enumerate(tests):
            sizes = [count(w for w in family if w[0] in H) for family in words.values()]
            if j>1:
                assert sum(sizes) <= c*last[i]
            last[i] = sum(sizes)
            excess = sum(max(0,k-1) for k in sizes)
            assert excess+len(level) <= c**(j-1)*len(L[1])
            stats["layer_tests"] += 1
            stats["graphs"] += len(level)
            stats["disconnected"] += sum(k>1 for k in sizes)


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
                Z = set(range(n)) - {(x+s)%n for x in X for s in S}
                check(n,S,{(-z)%n for z in Z},mu,stats)
    print(dict(stats))
