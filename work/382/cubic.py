# rational points on x^2+xy+y^2=3 through (1,1); product value v = x*y*(-x-y)
# look for 3-term (and longer) APs among values that include the double-root value -2
from fractions import Fraction as F
from math import gcd
import sys
N = int(sys.argv[1])
vals = {}
for q in range(1, N+1):
    for pp in range(-3*N, 3*N+1):
        if gcd(pp, q) != 1: continue
        k = F(pp, q)
        # x = 1 + s, y = 1 + k s ; (1+s)^2+(1+s)(1+ks)+(1+ks)^2 = 3
        # s*(3 + 3k) + s^2 (1 + k + k^2) = 0
        den = 1 + k + k*k
        s = -(3 + 3*k) / den
        x = 1 + s; y = 1 + k*s
        v = x*y*(-x-y)
        roots = tuple(sorted((x, y, -x-y)))
        vals[v] = roots
V = set(vals)
base = F(-2)
res = []
for v in V:
    if v == base: continue
    d = v - base
    # AP containing base and v: try extending both ways with step d and step d/2 etc.
    for step in (d, d/2):
        # members base + j*step
        js = [j for j in range(-12, 13) if base + j*step in V]
        # longest consecutive run containing 0
        lo = 0
        while lo-1 in js: lo -= 1
        hi = 0
        while hi+1 in js: hi += 1
        if hi - lo + 1 >= 3:
            res.append((hi-lo+1, step, [vals[base + j*step] for j in range(lo, hi+1)]))
res.sort(key=lambda r: -r[0])
for r in res[:10]:
    print(r[0], r[1], r[2])
print(len(res))
