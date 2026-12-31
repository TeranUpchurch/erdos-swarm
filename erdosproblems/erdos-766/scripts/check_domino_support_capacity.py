"""Exact interval certificate for the support-capacity domino estimate."""
from dataclasses import dataclass
from fractions import Fraction as F
from math import isqrt


A = F(2789, 2500)
C = F(17, 40)
TAU = F(43, 200)


@dataclass(frozen=True)
class Interval:
    low: F
    high: F

    def __add__(self, other):
        other = span(other)
        return Interval(self.low + other.low, self.high + other.high)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.high, -self.low)

    def __sub__(self, other):
        return self + -span(other)

    def __rsub__(self, other):
        return span(other) + -self

    def __mul__(self, other):
        other = span(other)
        products = (
            self.low * other.low, self.low * other.high,
            self.high * other.low, self.high * other.high,
        )
        return Interval(min(products), max(products))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = span(other)
        assert other.low > 0
        return self * Interval(1 / other.high, 1 / other.low)

    def square(self):
        values = (self.low**2, self.high**2)
        return Interval(F(0) if self.low <= 0 <= self.high else min(values), max(values))

    def sqrt(self):
        assert self.low >= 0
        scale = 10**10

        def root(x):
            return isqrt(x.numerator * scale**2 // x.denominator)

        return Interval(F(root(self.low), scale), F(root(self.high) + 1, scale))

    def halves(self):
        center = (self.low + self.high) / 2
        return Interval(self.low, center), Interval(center, self.high)

    @property
    def width(self):
        return self.high - self.low


def span(value):
    return value if isinstance(value, Interval) else Interval(F(value), F(value))


def maximum(*values):
    values = tuple(map(span, values))
    return Interval(max(v.low for v in values), max(v.high for v in values))


def minimum(*values):
    return -maximum(*(-span(v) for v in values))


def narrow_box(z, p, intercept, imbalance):
    m = intercept + imbalance * z.square()
    x = m.square()
    if x.low >= F(4, 3):
        return None
    p_cap, q_cap = (1 + z).sqrt(), (1 - z).sqrt()
    lower = maximum(0, m - q_cap, 2 * (x - 1 + z) / p_cap).low
    upper = minimum(p_cap, m - maximum(0, 2 * (x - 1 - z) / q_cap)).high
    p = Interval(max(lower, p.low), min(upper, p.high))
    if p.low > p.high:
        return None
    return m, x, p_cap, q_cap, p


def check_box(z, m, x, p_cap, q_cap, p, damping, multiplier, tau, covariance=F(0)):
    q = m - p
    p_second = maximum(p.square(), 2 * (x - 1 + z))
    q_second = maximum(q.square(), 2 * (x - 1 - z))
    sigma_lower = maximum(4 * (x - 1), p_second + q_second)
    sigma_upper = p_cap * p + q_cap * q
    if sigma_lower.low > sigma_upper.high:
        return True
    a_square = (2 * damping + covariance - multiplier * (q_cap - q)).square()
    b_square = (2 * damping + covariance - multiplier * (p_cap - p)).square()
    d_square = maximum(a_square, b_square)
    centered = p.square() + q.square()
    core = (2 * damping - damping**2) * x - 2 - 2 * z * (p - q) / m
    core += multiplier * (m * p * q - m * (q_cap * p + p_cap * q) + maximum(0, p_cap - q_cap) * q_second)
    core -= (F(4, 3) - x) / (4 * tau)

    root_two = span(2).sqrt()
    core += covariance * (x - root_two * (p_cap * p + q_cap * q))

    def at(sigma, refined):
        v = maximum(0, sigma - centered)
        lower = core + sigma.square() / x
        lower += (multiplier * q_cap + covariance * (root_two - 1)) * sigma
        linear = d_square * v
        if refined:
            linear = (a_square + b_square) * v / 2
            linear += (a_square - b_square).square() / (4 * multiplier**2)
        return lower - tau * (linear + multiplier**2 / 4 * v.square())

    alternatives = (False, True) if covariance else (False,)
    return any(
        at(sigma_lower, refined).low > 0 and at(sigma_upper, refined).low > 0
        for refined in alternatives
    )


def check(intercept, imbalance, damping, multiplier, tau, covariance=F(0)):
    assert tau * multiplier**2 * intercept**2 > 4
    assert (intercept + imbalance / 9)**2 > F(4, 3)

    todo = [(Interval(F(0), F(1, 3)), Interval(F(0), F(2)))]
    seen = 0
    while todo:
        z, p = todo.pop()
        seen += 1
        narrowed = narrow_box(z, p, intercept, imbalance)
        if narrowed is None:
            continue
        m, x, p_cap, q_cap, p = narrowed
        if not check_box(z, m, x, p_cap, q_cap, p, damping, multiplier, tau, covariance):
            assert max(z.width, p.width) > F(1, 10**7), (z, p)
            if z.width >= p.width:
                todo.extend((part, p) for part in z.halves())
            else:
                todo.extend((z, part) for part in p.halves())
    print(f"Support-capacity envelope at A={intercept}, C={imbalance}: {seen:,} exact boxes.")


if __name__ == "__main__":
    assert (F(6, 5) * F(179, 200))**3 < A**2
    assert 3 * C**2 / F(179, 200)**2 < (3 * A / 4)**2
    assert A**2 < (2 * F(537827, 10**6))**3
    check(A, C, F(9, 10), F(4), TAU)

    intercept = F(557, 500)
    imbalance = F(18, 25)
    minimum_degree = F(89, 100)
    assert (F(6, 5) * minimum_degree)**3 < intercept**2
    assert 3 * imbalance**2 / minimum_degree**2 < (4 * intercept / 3)**2
    assert intercept**2 < (2 * F(537313, 10**6))**3
    check(intercept, imbalance, F(253, 250), F(4573, 1000), F(24, 125))

    intercept = F(1111, 1000)
    imbalance = F(21, 20)
    assert (F(6, 5) * minimum_degree)**3 < intercept**2
    assert 3 * imbalance**4 / minimum_degree < (4 * intercept / 3)**4
    assert intercept**2 < (2 * F(536348, 10**6))**3
    check(intercept, imbalance, F(24, 25), F(35), F(2707, 10**5), F(163, 10))
