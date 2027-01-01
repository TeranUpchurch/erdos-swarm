"""Small slice proof in direction-repair.md. Desktop Codex, 2027-01-01."""
from collections import Counter
S = {0,1,2,3,6,9}
assert len({(x+y+z)%16 for x in S for y in S for z in S}) == 16


def visit(g, stats):
    j = len(g)
    if j < 16:
        lo = max([0]+[g[(j+s)%16]-1 for s in S if (j+s)%16<j])
        hi = min([3]+[g[(j-s)%16]+1 for s in S if (j-s)%16<j])
        for x in range(lo,hi+1):
            visit(g+(x,),stats)
        return
    dirs = []
    opposite = alternating = 0
    for i in range(4):
        a = g[i::4]
        lo, hi = min(a), max(a)
        if hi-lo > 2:
            return
        if hi-lo == 2:
            if a.count(lo)!=1 or a.count(hi)!=1:
                return
            dirs.append((a.index(hi)-a.index(lo))%4)
        else:
            opposite += a[0]!=a[2] and a[1]!=a[3]
            alternating += all(a[t]!=a[t-1] for t in range(4))
    assert len(dirs)<=3
    assert opposite+2*dirs.count(1)<=4
    assert alternating+2*dirs.count(2)<=4
    stats[len(dirs)] += 1


if __name__ == '__main__':
    stats = Counter()
    visit((0,),stats)
    print(stats)
