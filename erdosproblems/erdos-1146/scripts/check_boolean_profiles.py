"""Exact fixed-rule coefficients plus direct Decimal profile tests.
Desktop Codex for Teran Upchurch, 2026-12-31.
"""
from decimal import Decimal as D, getcontext
from fractions import Fraction
from math import comb

getcontext().prec = 70


def tables(k):
    rules = [0, 1]
    for n in range(k):
        rules = [a | (b << (1 << n)) for a in rules for b in rules
                 if a & b == a]
    return rules[1:-1]


def coefficients(rule, k):
    poly = [0]*(k+1)
    for mask in range(1 << k):
        if rule >> mask & 1:
            size = mask.bit_count()
            for j in range(k-size+1):
                poly[size+j] += (-1)**j*comb(k-size, j)
    return tuple(poly)


def moments(h, c, k):
    # E[p^i] from integral of i*t^(i-1)*tail above c.
    a = h/(1-h)
    integral = ((1+a)/(c+a)).ln()
    result = [D(1)]
    for i in range(1, k+1):
        result.append(c**i+i*a*(1+a)*integral-a*(1-c**i))
        integral = (1-c**i)/i-a*integral
    return result


def check(k):
    rules = tables(k)
    assert len(rules) == 7579
    polys = {coefficients(rule, k) for rule in rules}
    for m in (D(".01"), D(".1"), D(1)):
        c = D("1e-24")
        h = c*c.sqrt()/2
        J = (1+m)*(1+m).ln()/m
        p = moments(h, c, k)
        q = moments((1+m)*h, (1+m)*c/(1+m*c), k)
        mu = (q[1]-p[1])/p[1]/(1-q[1])
        for poly in polys:
            L, C = poly[1:3]
            I = sum(Fraction(poly[i], i-1) for i in range(2, k+1))
            assert C >= -comb(L, 2) and I >= -L*(L-1)
            limit = (1+m)*(L*(L-1)+C)+J*I.numerator/I.denominator/4
            u, v = [sum(a*b for a, b in zip(poly, law)) for law in (p, q)]
            value = (v-(1+mu)*u+mu*u*v)/(m*c*c)
            assert abs(value-limit) < D("1e-7"), (poly, value, limit)
            if any(poly[2:]):
                assert limit > 0 and value > 0
            else:
                assert L == 1 and limit == 0
    print(len(rules), "rules,", len(polys), "distinct polynomials passed")


if __name__ == "__main__":
    check(5)
