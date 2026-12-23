# roots r1+r2+r3=1, r1r2+r1r3+r2r3=0 ; polynomial t^3 - t^2 + c, c = -r1 r2 r3
# double-root member: c=0 (roots 0,0,1) and c = 4/27 (roots 2/3,2/3,-1/3)
# want c-values set containing AP of length 3 that contains a double-root member
from fractions import Fraction as F
from math import gcd
import sys
N = int(sys.argv[1])
vals = set()
for q in range(1, N+1):
    for pp in range(-4*N, 4*N+1):
        if gcd(pp, q) != 1: continue
        k = F(pp, q)
        # line through (1,0,0) in plane sum=1: r = (1 - s(1+k), s, k s)
        # condition r1r2+r1r3+r2r3 = 0 : (1 - s(1+k)) s (1+k) + k s^2 = 0
        # -> (1+k) - s((1+k)^2 - k) = 0
        den = (1+k)**2 - k
        s = (1+k)/den
        r = (1 - s*(1+k), s, k*s)
        vals.add(-r[0]*r[1]*r[2])
print(len(vals))
for base in (F(0), F(4,27)):
    for v in vals:
        if v == base: continue
        d = v - base
        for (a, b) in ((base+2*d, 'end'), (base-d, 'mid')):
            if a in vals:
                print(base, v, a, b)
