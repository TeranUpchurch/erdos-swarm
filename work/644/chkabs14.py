# Exact check of the two-anchor absorption plan (partial.md, Lemma Abs, round 14). Rows 2..8, anchors E1, E2, |E1 n E2| = s = 0.455.
from fractions import Fraction as Fr
F = lambda x: Fr(x).limit_denominator(4000)
P3 = {'3567': '0.135', '2348': '0.3175', '23458': '0.0025'}
A12 = {'257': '0.18', '467': '0.17', '3567': '0.015', '3468': '0.01', '568': '0.17'}      # E1 \ E2 (their pattern also contains E2)
A21 = {'45': '0.18', '26': '0.1825', '78': '0.1825'}                                  # E2 \ E1 (pattern also contains E1)
ABS = {'3': '0.20'}                                                                    # absorbed outside points (pattern also contains E1, E2)
s = F('0.455'); t = F('0.69')
st = lambda d: {frozenset(int(c) for c in k): F(v) for k, v in d.items()}
P3, A12, A21, ABS = st(P3), st(A12), st(A21), st(ABS)
assert sum(P3.values()) == s and sum(A12.values()) == 1-s and sum(A21.values()) == 1-s
# pattern conditions (P3 patterns = masks; the others contain anchor indices as noted)
for X in P3:
    for Y in P3: assert X & Y
    for Y in list(A12)+list(A21)+list(ABS): assert X & Y, (X, Y)
for X in A12:
    for Y in A21: assert X & Y, (X, Y)
loads = {j: sum(v for D in (P3, A12, A21, ABS) for S, v in D.items() if j in S) for j in range(2, 9)}
print('row loads', {j: float(v) for j, v in loads.items()})
assert all(v <= t for v in loads.values())
base3 = loads[3]-sum(ABS.values())
print('row 3 without absorbed mass:', float(base3), ' absorbable up to', float(t-base3))
common = frozenset.intersection(*P3)
print('rows common to all P3-masks:', sorted(common), ' OK')
