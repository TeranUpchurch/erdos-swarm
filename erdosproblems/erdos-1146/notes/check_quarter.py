"""Exhaustive quarter-fold tests and exact small independent densities."""
from collections import Counter
from check_projection import smooth


def check(k,stats):
    N = 1<<k
    Q,D = N//4,N//2
    S = smooth(k,k)
    T = smooth(k-1,k-1)
    possible = {a for a in range(N) if (2*a+1)%N not in S}
    nexts = {x:{y for y in possible if y>x and (x+y+1)%N not in S} for x in possible}
    best = 0
    def visit(A,options):
        nonlocal best
        best = max(best,len(A))
        occ = Counter(x%Q for x in A)
        n = Counter(occ.values())
        sel = {x%D for x in A if (x+D)%N in A or (x+Q)%N in A}
        assert 2*len(sel)==len(A)+n[3]-n[1]
        assert all((x+y+1)%D not in T for x in sel for y in sel)
        assert all(Q-1-i not in occ for i in occ)
        assert D-len(A)==4*(Q//2-len(occ))+3*n[1]+2*n[2]+n[3]
        stats["sets"] += 1
        stats["loss"] += n[1]>n[3]
        stats["gain"] += n[1]<n[3]
        for x in options:
            visit(A|{x},options&nexts[x])
    visit(set(),possible)
    print(N,best,flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    stats = Counter()
    for k in range(3,6):
        check(k,stats)
    print(dict(stats))
