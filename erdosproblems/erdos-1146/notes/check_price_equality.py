"""Equality cases for prices32.md. Desktop Codex, 2027-01-02."""
from check_prices32 import patterns, compatible, possible, total, steps
from collections import Counter


def check(edges):
    low = {x for x,y in edges}
    high = {y for x,y in edges}
    assert not low & high
    assert (len(low),len(high)) in ((4,6),(6,4),(6,6))
    assert {x^16 for x in low} != low
    h = [int(i in high)-int(i in low) for i in range(32)]
    # Check all active blocks force the same cut size when minimizing.
    sizes = {1,2,3}
    for i in range(8):
        r, s = h[i::8].count(-1), h[i::8].count(1)
        if r:
            values = {p: r*(4-p)+s*p for p in range(r,5-s)}
            sizes &= {p for p,v in values.items() if v==min(values.values())}
    assert sizes == ({1,2,3} if len(low)==len(high) else {3} if len(low)==6 else {1})
    # Difference inequalities for the eight unknown block midpoints.
    d = [[0 if i==j else 1000 for j in range(8)] for i in range(8)]
    for x in range(32):
        for s in steps:
            y = (x+s)%32
            d[x%8][y%8] = min(d[x%8][y%8],1+h[x]-h[y])
    for k in range(8):
        for i in range(8):
            for j in range(8):
                d[i][j] = min(d[i][j],d[i][k]+d[k][j])
    assert all(t==0 for row in d for t in row)
    return len(low),len(high)


def leaders():
    out = {}
    patterns((0,),out)
    odd = {tuple(((x+i)%32,(y+i)%32) for x,y in E):p
           for E,p in out.items() for i in range(1,32,2)}
    seen = set()
    for E,p in out.items():
        for G,q in odd.items():
            if not (E or G) or not all(compatible(e,f) for e in E for f in G):
                continue
            if not possible(E+G):
                continue
            counts,cost = total(p+q)
            if 288*cost != 19*sum(counts):
                continue
            key = min(tuple(sorted(((x-i)%32,(y-i)%32) for x,y in E+G)) for i,_ in E+G)
            if key not in seen:
                seen.add(key)
                yield key


if __name__ == '__main__':
    print(Counter(check(E) for E in leaders()))
