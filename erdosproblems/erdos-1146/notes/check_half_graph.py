"""Exact subset and directed component comparison for the reflection criterion."""
from itertools import product
from collections import Counter
from check_projection import smooth


def test(k,m,stats):
    N=2**k
    S={0}
    for _ in range(m):
        S={(x+s)%N for x in S for s in smooth(k,k)}
    best=0
    choices={}
    for signs in product((0,1,2),repeat=N//2):
        A={i if a==1 else N-1-i for i,a in enumerate(signs) if a}
        if all((a+b+1)%N not in S for a in A for b in A):
            best=max(best,len(A))
            choices[frozenset(min(a,N-1-a) for a in A)]=True
        stats["assignments"] += 1
    max_pairs=0
    for mask in range(1<<(N//2)):
        I={i for i in range(N//2) if mask>>i&1}
        live=I|{N-1-i for i in I}
        path={x:{(x-s)%N for s in S}&live for x in live}
        for y in live:
            for x in live:
                if y in path[x]:
                    path[x]|=path[y]
        good=all(N-1-x not in path[x] or x not in path[N-1-x] for x in live)
        assert good==(frozenset(I) in choices)
        if good:
            max_pairs=max(max_pairs,len(I))
        stats["deletions"] += 1
    assert best==max_pairs


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    stats=Counter()
    for k in range(1,5):
        for m in (1,2,3):
            test(k,m,stats)
    print(dict(stats))
