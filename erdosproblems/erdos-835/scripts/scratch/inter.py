"""Forced intersection numbers for the derived chain S(t,t+1,t+p), t=2..p-2, p=k+1 prime.
x_i: blocks meeting a fixed block in i points; y_i: blocks meeting a fixed non-block (t+1)-set in i points."""
from fractions import Fraction as F
from math import comb
from sympy import primerange
def lam(t, k, v, j): return F(comb(v - j, t - j), comb(k - j, t - j))
def solve(t, k, v, block):
    # sum_i C(i,j) z_i = R_j for j=0..t ; z_i for i=0..t (z_{t+1..k}: block-> only itself excluded, non-block -> 0)
    R = [(lam(t, k, v, j) - (1 if block else 0)) * comb(k, j) for j in range(t + 1)]
    if block: R[t] = 0  # no other block shares t points with a block
    z = [F(0)] * (t + 1)
    for i in range(t, -1, -1): z[i] = R[i] - sum(comb(m, i) * z[m] for m in range(i + 1, t + 1))
    return z
bad = []
for p in primerange(5, 400):
    for t in range(2, p - 1):
        k, v = t + 1, t + p
        for block in (True, False):
            z = solve(t, k, v, block)
            if any(q < 0 or q.denominator != 1 for q in z) or any(l.denominator != 1 for l in (lam(t, k, v, j) for j in range(t + 1))):
                bad.append((p, t, block, [str(q) for q in z][:6])); break
print('violations:', len(bad)); print(bad[:20])
