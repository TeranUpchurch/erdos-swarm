"""Certify the quadratic imbalance envelope for the #766 domino links."""
from fractions import Fraction as F
from math import sqrt


INTERCEPT = F(1404, 1250)
QUADRATIC = F(43, 100)
TANGENT = F(89, 100)


def variance_guess(x, z, upper):
    """Locate a candidate tangency. Only the rational certificate uses the result."""
    lo, hi = 0.0, float(upper)
    x, z, tangent = float(x), float(z), float(TANGENT)
    low = 4 * (x - 1)

    def value(v):
        sigma = low + 2 * v
        return sigma * sigma / x - 2 * sqrt(
            (sigma - x / 2) * (tangent * tangent * v + 2 * z * z / x)
        )

    for _ in range(32):
        left, right = (2 * lo + hi) / 3, (lo + 2 * hi) / 3
        if value(left) <= value(right):
            hi = right
        else:
            lo = left
    return F(round((lo + hi) * 5 * 10**8), 10**9)


def lower_bound(x, z, ratio, max_variance):
    """Minimize a rational quadratic lower bound over the variance interval."""
    low = 4 * (x - 1)
    j0 = (2 * TANGENT - TANGENT**2) * x + low**2 / x - 2
    j0 -= ratio * (low - x / 2) + 2 * z**2 / (x * ratio)
    j1 = 4 * low / x - 2 * ratio - TANGENT**2 / ratio
    v = min(max(F(0), -j1 * x / 8), max_variance)
    return j0 + j1 * v + 4 * v**2 / x


def check():
    smallest = F(1)
    for i in range(1000):
        z_left, z_right = F(i, 3000), F(i + 1, 3000)
        x = (INTERCEPT + QUADRATIC * z_left**2)**2
        max_variance = F(4, 3) - x
        if max_variance <= 0:
            break
        v = variance_guess(x, z_right, max_variance)
        sigma = 4 * (x - 1) + 2 * v
        chosen = sqrt(float((TANGENT**2 * v + 2 * z_right**2 / x) / (sigma - x / 2)))
        ratio = F(round(chosen * 10**8), 10**8)
        assert ratio > 0
        margin = lower_bound(x, z_right, ratio, max_variance)
        assert margin > 0, (i, margin)
        smallest = min(smallest, margin)

    assert (INTERCEPT + QUADRATIC / 9)**2 > F(4, 3)
    assert 3 * QUADRATIC**2 / F(9, 10)**2 < (3 * INTERCEPT / 4)**2
    assert F(27, 25)**3 < INTERCEPT**2  # Minimum-degree pruning permits 0.9.
    assert INTERCEPT**2 < (2 * F(540267, 10**6))**3
    print(f"Quadratic domino envelope certified. Minimum margin {float(smallest):.7g}.")


if __name__ == "__main__":
    check()
