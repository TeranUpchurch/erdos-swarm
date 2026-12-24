# Anchored Theorem B: any member E0; A = V \ E0 (mass n-1), B = E0 (mass 1); r-1 rows; masks over rows.
# Conditions: B's masks nonempty and pairwise intersecting; every A-mask meets every B-mask.  Value = min max row load.
# python bplus14.py r N tl n1 n2 ...
import sys
from conf14 import completion
R = int(sys.argv[1]); N = int(sys.argv[2]); tl = float(sys.argv[3])
for ns in sys.argv[4:]:
    n = float(ns)
    L, plan = completion([(1, n-1), (0, 1.0)], 1, N, tl, R=R)
    print('r', R, 'n', n, 'anchored value', L, 'n-1', round(n-1, 4), flush=True)
    for a in plan: print('   atom', a, [(bin(S)[2:].zfill(R-1)[::-1], m) for S, m in plan[a]])
