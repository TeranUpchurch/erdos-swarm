#!/usr/bin/env python3
"""Cycle types (single permutations) of order 2..6 on v in [vmin, vmax] points, as gsearch specs."""
import sys, random
from math import lcm
vmin, vmax = int(sys.argv[1]), int(sys.argv[2])
out = []
def parts(v, allowed):
    # multisets of cycle lengths from `allowed` (descending) summing to v
    def rec(rem, mx):
        if rem == 0: yield []; return
        for L in allowed:
            if L <= mx and L <= rem:
                for rest in rec(rem - L, L): yield [L] + rest
    yield from rec(v, max(allowed))
for v in range(vmin, vmax + 1):
    for order in (2, 3, 4, 5, 6):
        allowed = sorted({d for d in range(1, order + 1) if order % d == 0}, reverse=True)
        for p in parts(v, allowed):
            if lcm(*p) != order: continue
            if p.count(1) > 10: continue          # too many fixed points: almost no symmetry
            out.append(f"ct:{'.'.join(map(str, p))}")
random.Random(901).shuffle(out)
print('\n'.join(out))
