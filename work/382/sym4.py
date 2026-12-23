# M(t) = (t^2-a)(t^2-b) family: c-values correspond to w with 2+2w, 2-2w squares (sigma=2 normalisation,
# double-root member w=1). Need 1, w1^2, w2^2 in AP (any order).
from fractions import Fraction as F
from math import gcd
import sys
N = int(sys.argv[1])
W = set()
for q in range(1, N+1):
    for p in range(-N, N+1):
        if gcd(p, q) != 1: continue
        m = F(p, q)
        # circle A^2+B^2=4 through (0,2): A = 4m/(1+m^2)
        A = 4*m/(1+m*m)
        w = (A*A - 2)/2
        W.add(w*w)
print(len(W))
one = F(1)
for x in W:
    if x == one: continue
    for y in (2*x - one, 2*one - x, (x+one)/2):
        if y in W and y != one and y != x:
            print('AP', one, x, y)
