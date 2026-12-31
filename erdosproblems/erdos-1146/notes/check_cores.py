"""Exhaust core ideals at small orders and compute the all-gaps candidate."""
from heapq import heappop, heappush
from fractions import Fraction as Q
from itertools import product


def compute(d):
    L = 2**d
    steps = {L}
    for a in range(2*d+1):
        s = 2**a
        while s<=d*L:
            steps.add(L+s)
            s *= 3
    dist = [L*(d+2)]*L
    dist[0] = 0
    todo = [(0,0)]
    while todo:
        du,u = heappop(todo)
        if du != dist[u]:
            continue
        for t in steps:
            v = (u+t)%L
            if du+t<dist[v]:
                dist[v] = du+t
                heappush(todo,(dist[v],v))
    assert max(dist)<L*(d+1)
    assert all(a%L==i for i,a in enumerate(dist))

    def size(b):
        num = 12*(L*sum(t*t for t in b)-sum(b)**2)-L*L*(L*L-1)
        assert num%(24*L*L)==0
        return num//(24*L*L)

    candidate = size(dist)
    count = largest = 0
    if d<=4:
        caps = [a//L for a in dist]
        for c in product(*(range(h+1) for h in caps)):
            b = [i+(h-1)*L for i,h in enumerate(c)]
            if any(b[i]-t>b[(i-t)%L] for t in steps for i in range(L)):
                continue
            B = {i+j*L for i,h in enumerate(c) for j in range(h)}
            assert 0 not in B
            hooks = [z-y for z in B for y in range(z) if y not in B]
            assert all(h%t for h in hooks for t in steps)
            assert size(b)==len(hooks)
            count += 1
            largest = max(largest,len(hooks))
        assert largest>=candidate
    return L,candidate,count,largest,float(Q(candidate,L*L))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for d in range(1,17):
        print(*compute(d))
