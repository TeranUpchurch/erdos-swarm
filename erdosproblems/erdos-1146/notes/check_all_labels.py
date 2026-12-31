"""Exact integer lattice checks. No floating point rank tests."""
from collections import Counter
from fractions import Fraction as Q
from check_prefix import layers
from check_transport import pair


def contains(rows, target):
    # Euclidean elimination with unimodular row operations.
    if not target:
        return True
    work = [list(r) for r in rows]
    while True:
        nz = [i for i,r in enumerate(work) if r[0]]
        if not nz:
            return target[0] == 0 and contains([r[1:] for r in work], target[1:])
        i = min(nz, key=lambda i: abs(work[i][0]))
        pivot = work.pop(i)
        if len(nz) == 1:
            break
        work = [[a-(r[0]//pivot[0])*b for a,b in zip(r,pivot)] for r in work]
        work.append(pivot)
    q, rem = divmod(target[0],pivot[0])
    return rem == 0 and contains([r[1:] for r in work],
                                [a-q*b for a,b in zip(target,pivot)][1:])


def marks(words, order):
    cols = [s for s in order if any(w[s] for w in words)]
    base = next(iter(words))
    diff = [[w[s]-base[s] for s in cols] for w in words]
    d = len(cols)
    marked = {s for i,s in enumerate(cols)
              if not contains([r[i:] for r in diff], [1]+[0]*(d-i-1))}
    good = all(contains(diff, [int(h==i)-int(h==0) for h in range(d)])
               for i in range(1,d))
    assert cols[0] in marked and (len(marked)==1) == good
    return marked


def check(n,S,X,mu,stats):
    L = layers(n,X,S)
    eps, x = Q(len(L[1]),n), Q(len(X),n)
    c = (1+mu*(1-x))/(1+mu*x)
    words = {x:{(0,)*n} for x in X}
    last = None
    for j,level in enumerate(L[1:],1):
        new = {}
        counts = Counter()
        bad = 0
        for v in level:
            new[v] = {tuple(a+int(i==s) for i,a in enumerate(w))
                      for s in S for w in words.get((v-s)%n,())}
            active = marks(new[v], sorted(S))
            counts.update(active)
            bad += len(active)>1
            stats["endpoints"] += 1
            stats["extra_marks"] += len(active)-1
        assert len(level)+bad <= c**(j-1)*len(L[1])
        if last is not None:
            for s in S:
                assert counts[s] <= c*last[s]
                stats["comparisons"] += 1
        words, last = new, counts


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    # An index-two defect invisible to rational rank.
    assert marks({(2,0),(0,2)},[0,1]) == {0,1}
    assert marks({(1,1,0),(0,1,1),(1,0,1)},[0,1,2]) == {0}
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
