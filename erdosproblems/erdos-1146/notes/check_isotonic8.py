"""Exact eight-point tests for isotonic-flow.md. Desktop Codex, 2027-01-02."""
from collections import Counter
from fractions import Fraction as F

N = 8
S = {1,2,3,4,6}
D = 840  # common multiple of all possible pool sizes
indices = [tuple(i for i in range(N) if m >> i & 1) for m in range(256)]


def heights(f=(0,)):
    j = len(f)
    if j == N:
        yield f
        return
    lo = max([0]+[f[(j+s)%N]-1 for s in S if (j+s)%N<j])
    hi = min([2]+[f[(j-s)%N]+1 for s in S if (j-s)%N<j])
    for x in range(lo,hi+1):
        yield from heights(f+(x,))


def project(A, closed, edges):
    left = 255
    z = [0]*8
    while left:
        best = -1
        block = 0
        for mask in closed:
            m = mask & left
            if m:
                value = (A&m).bit_count()*D//m.bit_count()
                if value > best:
                    best,block = value,m
                elif value == best:
                    block |= m
        assert block
        for i in indices[block]:
            z[i] = best
        left ^= block
    # Test the projection conditions directly, regardless of how z was found.
    diff = [z[i]-D*(A>>i&1) for i in range(N)]
    assert sum(diff)==sum(x*y for x,y in zip(diff,z))==0
    assert all(z[i]<=z[j] for i,j in edges)
    assert all(sum(diff[i] for i in indices[m])>=0 for m in closed)
    return z,diff


def test():
    assert len({(x+y)%8 for x in S|{0} for y in S|{0}})==8
    stats = Counter()
    for f in heights():
        stats['lists'] += 1
        edges = [(i,(i+s)%8) for i in range(8) for s in S if f[(i+s)%8]==f[i]+1]
        closed = [m for m in range(256) if all((m>>i&1)<=(m>>j&1) for i,j in edges)]
        for A in range(256):
            z,diff = project(A,closed,edges)
            cost = sum(x*y for x,y in zip(diff,f))
            gini = sum((2*i-7)*x for i,x in enumerate(sorted(z)))
            enter = sum((A>>i&1)<(A>>j&1) for i,j in edges)
            leave = sum((A>>i&1)>(A>>j&1) for i,j in edges)
            assert F(gini-16*cost,16*D) >= F(enter,12)-F(leave,3)
            stats['cuts'] += 1
            stats['departures'] += bool(leave)
    return stats


if __name__ == '__main__':
    print(test())
