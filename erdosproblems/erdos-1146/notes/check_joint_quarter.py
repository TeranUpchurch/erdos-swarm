"""Exact local tests for joint-quarter.md. Desktop Codex, 2027-01-01."""
from itertools import product
from check_quarter_repair import S


def orbit_checks():
    count = 0
    for f in product(range(2), repeat=4):
        for a in product(range(2), repeat=4):
            g = [x-y for x,y in zip(f,a)]
            if any(abs(g[i]-g[i-1]) > 1 for i in range(4)):
                continue
            p = sum(a)
            c = sum(a[i]<a[j] and f[i]<f[j] for i in range(4) for j in range(4))
            e = sum(a[i]>a[j] and f[i]<f[j] for i in range(4) for j in range(4))
            assert e <= 1
            loss = p*(4-p)-c-3*e
            assert loss >= 0
            if e:
                assert loss == 0
            elif 0 < p < 4 and loss == 0:
                assert min(g) == max(g)
            count += 1
    return count


def slices(f):
    j = len(f)
    if j == 16:
        r = sum(abs(f[i]-f[i+8])==2 for i in range(8))
        alternating = 0
        for i in range(4):
            a = f[i::4]
            alternating += max(a)-min(a)==1 and all(a[j]!=a[j-1] for j in range(4))
        assert alternating+2*r <= 4
        return 1
    # The two-step diameter is two, and a minimum has been translated to zero.
    lo = max([0]+[f[(j+s)%16]-1 for s in S if (j+s)%16<j])
    hi = min([2]+[f[(j-s)%16]+1 for s in S if (j-s)%16<j])
    return sum(slices(f+(t,)) for t in range(lo,hi+1))


def scalar(n):
    count = 0
    for w in range(n//2+1):
        for m in range(n//2+1):
            if w*(n-w) <= m*m:
                assert (2*m+w+min(w,n-2*m))**2 <= 4*m*n+w*(n-w)
                count += 1
    return count


if __name__ == '__main__':
    print(orbit_checks(), slices((0,)), scalar(1024))
