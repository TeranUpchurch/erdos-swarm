"""Exact rational check of the affine envelope in the domino variance bound."""
from fractions import Fraction as F
from math import isqrt


def sqrt_upper(value):
    assert value >= 0
    scale = 10**12
    return F(isqrt(value.numerator * scale**2 // value.denominator) + 1, scale)


def check():
    intercept, slope = F(113, 100), F(1, 8)
    for i in range(198):
        z_left, z_right = F(i, 1000), F(i + 1, 1000)
        x = (intercept + slope * z_left)**2
        variance = F(4, 3) - x
        if variance <= 0:
            break
        low = 4 * (x - 1)
        first = variance * (F(3, 2) * x - F(4, 3))
        second = max(F(0), variance * (2 * (1 + z_right) * low - F(3, 2) * low**2) / x)
        lower_margin = 5 * x - 6 - 2 * z_right + 2 * variance
        lower_margin -= 2 * sqrt_upper(first) + sqrt_upper(second)
        assert lower_margin > 0, (i, lower_margin)
    assert (intercept + slope * F(198, 1000))**2 > F(4, 3)

    # Bound the exponential tail from degree two by a geometric series.
    t = 2 * slope**2 / (9 * intercept**2)
    exp_upper = 1 + t + t*t / (2 * (1 - t))
    assert intercept**2 * exp_upper**3 / 8 < F(543923, 10**6)**3
    print("Domino affine envelope and matching-deletion coefficient checked")


if __name__ == "__main__":
    check()
