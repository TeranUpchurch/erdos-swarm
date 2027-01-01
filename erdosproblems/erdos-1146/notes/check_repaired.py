"""Check repaired cut margins in units of 1/N^2. Desktop Codex, 2027-01-01."""
from collections import Counter
from itertools import product
from check_tight_flow import maxima, smooth


def check(n, S, stats):
    d = n//2
    V, fs = maxima(n, S)
    Q, _ = maxima(d, {s % d for s in S})
    for f in fs:
        edges = [(x, (x+s)%n) for x in range(n) for s in S
                 if s != d and f[(x+s)%n] > f[x]]
        vertical = [(x, x^d) for x in range(n) if f[x^d] > f[x]]
        b = len(vertical)
        loss = b*b - V + 4*Q
        assert loss >= 0
        stats['lists'] += 1
        if 3*b > n:
            stats['large'] += 1
            stats['covered'] += int(loss <= b*(n-2*b))
        h = [n*t-sum(f) for t in f]
        for mask in range(1 << n):
            def a(x):
                return mask >> x & 1
            if any(a(x) > a(y) for x,y in edges):
                continue
            stats['cuts'] += 1
            q = sum(a(y)>a(x) for x,y in vertical)
            r = sum(a(y)<a(x) for x,y in vertical)
            e = sum(f[x]==f[x+d] and a(x)!=a(x+d) for x in range(d))
            margin = 2*(sum(a(x)*h[x] for x in range(n))-b*(q-r))
            basic = q*(n-q-2*b)+2*r*(b-q-r)
            refined = q*(n-2*q)+2*r*(b-q-r)+e*(n-2*b-2*e-2*r)
            assert margin >= max(basic, refined-loss)
            if basic < 0:
                stats['hard'] += 1
                assert refined >= b*(n-2*b)
            assert margin >= 0


if __name__ == '__main__':
    stats = Counter()
    for bits in product(range(2), repeat=6):
        S = {0,4} | {s for s,b in zip([1,2,3,5,6,7],bits) if b}
        if any(s%2 for s in S):
            check(8, S, stats)
    for n in (4,16):
        check(n, set(smooth(n)), stats)
    print(stats)
