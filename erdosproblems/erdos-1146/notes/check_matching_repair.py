"""Check positive quarter repair on normalized slices, desktop Codex 2027-01-01."""
from collections import Counter

S = {0,1,2,3,6,8,9,12}
assert {(x+y)%16 for x in S for y in S} == set(range(16))


def visit(g, stats):
    i = len(g)
    if i < 16:
        lo = max([0]+[g[(i+s)%16]-1 for s in S if (i+s)%16<i])
        hi = min([2]+[g[(i-s)%16]+1 for s in S if (i-s)%16<i])
        for v in range(lo,hi+1):
            visit(g+(v,),stats)
        return
    r = extra = 0
    for j in range(4):
        a = g[j::4]
        if max(a)-min(a)==2:
            assert a.count(0)==a.count(2)==1 and a[(a.index(0)+1)%4]==2
            r += 1
        else:
            extra += a[0]!=a[2] and a[1]!=a[3]
    assert 2*r+extra <= 4
    stats[r] += 1


if __name__ == '__main__':
    stats = Counter()
    visit((0,),stats)
    print(stats)
