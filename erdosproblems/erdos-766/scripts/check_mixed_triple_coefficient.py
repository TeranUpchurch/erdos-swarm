"""Check the coefficient bound from the mixed-triple inequalities."""
from fractions import Fraction as F
from math import isqrt

y = F(88257, 10**6)
scale = 10**12
value = y / (1 + y)
sqrt_lower = F(isqrt(value.numerator * scale**2 // value.denominator), scale)
r_upper = 1 - 2 * sqrt_lower
assert F(1, 3) < r_upper < F(1, 2)
assert 2 * value > 2 * r_upper**3 + (1 - 2 * r_upper)**3
assert (1 + y) / 8 < F(514297, 10**6)**3
print("Mixed-triple coefficient certified")
