"""Local rational certificate for clique-interval.md. Desktop Codex 2027-01-01."""
from fractions import Fraction as F
from collections import Counter

S = {0, 1, 2, 3, 6, 9}
assert len({(x+y+z)%16 for x in S for y in S for z in S}) == 16


def visit(f, stats):
    j = len(f)
    if j == 16:
        types = []
        for i in range(4):
            a = f[i::4]
            lo, hi = min(a), max(a)
            assert hi-lo <= 2
            types.append((a.count(lo),a.count(hi)) if hi-lo == 2 else (0,0))
        stats[tuple(sorted(types))] += 1
        return
    lo = max([0]+[f[(j+s)%16]-1 for s in S if (j+s)%16<j])
    hi = min([3]+[f[(j-s)%16]+1 for s in S if (j-s)%16<j])
    for x in range(lo,hi+1):
        visit(f+(x,),stats)


def check(types):
    active = [(r,s) for r,s in types if r]
    R = sum(r*s for r,s in active)
    if not R:
        return F(0)
    penalty = sum(F(8*r*s,r+s) for r,s in active)
    lower = sum(min(r*(4-p)+s*p for p in range(r,5-s)) for r,s in active)
    deviations = [sum((r+s)*int(j*(r+s)<12*r)-r for r,s in active)
                  for j in range(12)]
    assert sum(deviations) == 0
    variance = F(sum(x*x for x in deviations),12*16)
    extra = (penalty+4*variance-lower)/(8*R)
    assert extra <= F(3,32)
    return extra


if __name__ == '__main__':
    stats = Counter()
    visit((0,),stats)
    print(sum(stats.values()),len(stats),max(map(check,stats)))
