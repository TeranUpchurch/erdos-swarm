"""Exhaustive small odds minimizers. Desktop Codex, 2026-12-31."""
from fractions import Fraction
from functools import lru_cache
from math import expm1, log, log1p


def shift(x, h, n):
    return ((x << h) | (x >> (n-h))) & ((1 << n)-1)


@lru_cache(None)
def minimum(n, steps):
    best, pairs = None, []
    for x in range(1, 1 << n):
        y = x
        for h in steps:
            y |= shift(x, h, n)
        if y == (1 << n)-1:
            continue
        u, v = x.bit_count(), y.bit_count()
        value = Fraction(n*(v-u), u*(n-v))
        if best is None or value < best:
            best, pairs = value, []
        if value == best:
            pairs.append((x, y))
    return best, pairs


def pair_check(n, l, steps, mu, u, v, masks):
    a = minimum(n//l, tuple(h//l for h in steps if h % l == 0))[0]
    b = minimum(l, tuple(sorted({h % l for h in steps} - {0})))[0]
    a = a if a is not None else 100
    b = b if b is not None else 100
    x, y = Fraction(u.bit_count(), n), Fraction(v.bit_count(), n)

    def second(w):
        return Fraction(l*sum((w & mask).bit_count()**2 for mask in masks), n*n)

    U, V = second(u), second(v)
    assert (1+mu*x)*V-(1+mu*(1-y))*U <= 2*mu*x*y
    assert V-U >= b*(U-x*y)
    assert (b-mu)*U <= (b+2*mu)*x*y
    assert x*(a-mu*(1-y)) <= a*(1+a)*U


def check(n, steps):
    mu, pairs = minimum(n, steps)
    count = 0
    for l in (2, 4, 8):
        if l >= n:
            break
        a, _ = minimum(n//l, tuple(h//l for h in steps if h % l == 0))
        if a == 0:
            continue
        a = float(a) if a is not None else 100.
        for u, v in pairs:
            x, y = u.bit_count()/n, v.bit_count()/n
            d = max((shift(u, h, n) & ~u).bit_count()/n for h in range(0, n, l))
            k = (1+mu*(1-y))/(1+mu*(x-d))
            masks = [sum(1 << i for i in range(j, n, l)) for j in range(l)]
            pair_check(n, l, steps, mu, u, v, masks)
            for r in (.125, .333, .5, .75, .99):
                def moment(w):
                    return sum(((w & m).bit_count()*l/n)**r for m in masks)/l
                A, B = moment(u)-x, moment(v)-y
                assert B <= k*A+1e-12
                assert (r*a/(1+a)+1-k)*A <= y-x+1e-12
                count += 1
    return count


def clipped_check():
    c = 1e-12
    h = c**1.5/2

    def moments(r, d):
        a = r/(1-r)
        L = log((1+a)/(d+a))
        return d+a*(1+a)*L-a*(1-d), d*d+2*a*(1+a)*(1-d-a*L)-a*(1-d*d)

    for m in (.01, .1, 1):
        def tail(r, t):
            return r*(1-t)/(r+(1-r)*t)
        assert tail(h, 1) == 0 and tail(h, 0) == 1
        for t in (h, c, .25, .75):
            w = (1+m)*t/(1+m*t)
            P = tail(h, w)
            assert abs(tail((1+m)*h, w)/tail(h, t)-1) < 1e-12
            assert abs(tail((1+m)*h, w)*(1+m*P)/((1+m)*P)-1) < 1e-12
        x, U = moments(h, c)
        y, V = moments((1+m)*h, (1+m)*c/(1+m*c))
        mu = (y-x)/(x*(1-y))
        J = (1+m)*log1p(m)/m
        gap = (1+mu*x)*V-y/x*U
        assert abs(gap/(m*c*c)-(1+m+J/4)) < .0001
        assert abs((m-mu)/(m*c**.5)-J/2) < .0001
        assert gap < mu*(x*y+(x-U)*(y-V))
    print("clipped limits checked")


def sparse_check():
    # Descending quantiles satisfying both relaxed constraints.
    # For a prefix of length j the output must cover ceil(g_b(j/n)*n).
    n = 1 << 17
    for a, b in ((.05, .05), (.2, .05), (.05, .2)):
        p = [.1/i for i in range(1, n+1)]
        q = [(1+a)*v/(1+a*v) for v in p]
        i = 0
        for j, v in enumerate(p, 1):
            while i < n and i < (1+b)*j/(1+b*j/n):
                q[i] = max(q[i], v)
                i += 1
        x, y = sum(p)/n, sum(q)/n
        l, u = 20*y, .05
        A, B = a*(1-u)/(1+a*u), b*(1-y/l)
        D = A+a*B
        s = (A-B)/D
        lower = B-D*s/expm1(s*log(u/l))
        assert .7*min(a, b) < lower <= (y-x)/x
        print("sparse lower and observed", lower, (y-x)/x)


def split_check():
    # Non-minimizers included. Cap either odds bound to vary the sign of s.
    n = 16
    steps = (1, 2, 4, 8)
    odds = float(minimum(4, (1, 2))[0])
    signs = set()
    count = 0
    for mask in range(1, 1 << n):
        out = mask
        for h in steps:
            out |= shift(mask, h, n)
        x, y = mask.bit_count()/n, out.bit_count()/n
        if y == 1:
            continue
        l, u = (2*y+1)/3, (y+2)/3
        for a in (.125, odds):
            A = a*(1-u)/(1+a*u)
            for b in (.125, odds, A/(1-y/l)):
                if b > odds:
                    continue
                B = b*(1-y/l)
                D = A+a*B
                s = (A-B)/D
                T = log(u/l)
                near = abs(s) < 1e-12
                signs.add(0 if near else (1 if s > 0 else -1))
                loss = D/T if near else D*s/expm1(s*T)
                assert (y-x)/x >= B-loss-1e-12
                count += 1
    assert signs == {-1, 0, 1}
    print(count, "threshold splits passed")


if __name__ == "__main__":
    split_check()
    sparse_check()
    clipped_check()
    total = sum(check(8, tuple(h for h in range(1, 8) if mask >> h & 1))
                for mask in range(2, 256, 2))
    for steps in ((1, 2, 4, 8), (1, 2, 3, 4, 6, 8, 9, 12)):
        total += check(16, steps)
    print(total, "moment comparisons passed")
    print(total//5, "exact pair checks passed")
