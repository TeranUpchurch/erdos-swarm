# Complete family on universe u=5/3 (k=1): two edges with |E1 cap E2| = p; s further rows. Min max load (upper bound by search).
# atoms: P = E1 cap E2 (self-adjacent, adjacent to all), Q1,Q2, O (outside). usage: python pairopen.py tl s u p...
import sys
from fractions import Fraction as Fr
from cov import static
tl = float(sys.argv[1]); s = int(sys.argv[2]); u = float(Fr(sys.argv[3]))
for q in sys.argv[4:]:
    p = float(Fr(q)); m = [p, 1-p, 1-p, u-2+p]
    if m[3] < -1e-9: print(q, 'outside<0'); continue
    m[3] = max(0, m[3])
    best = 9
    for seed in range(3):
        r = static(m, [(0, 0), (0, 1), (0, 2), (0, 3), (1, 2)], s, target=2/3, tl=tl/3, seed=seed)
        if r[0] < best: best, b = r[0], r
        if best < 2/3+1e-6: break
    print(q, round(p, 4), round(best, 5), [('P12O'[a], ''.join(str(j) for j in range(s) if S >> j & 1), round(x, 3)) for a, S, x in b[1]], flush=True)
