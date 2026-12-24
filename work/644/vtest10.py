# sanity test: exact DD vertex enumeration of verify10 vs brute force on random small polytopes and on profile leaves
import sys, random, pickle
sys.argv = ['x', '139', '200', '21', '50']
import verify10 as V
from fractions import Fraction as Fr
rng = random.Random(1); bad = 0
for trial in range(300):
    n = rng.choice([2, 3, 4]); C = V.box([0]*n, [rng.choice([1, Fr(1, 2), 2]) for _ in range(n)])
    for _ in range(rng.randint(1, 5)):
        C.append(tuple([Fr(rng.randint(0, 6), 4)]+[Fr(rng.randint(-3, 3)) for _ in range(n)]))
    a = V.vertices(C, n); b = V.vertices_bf(C, n)
    if a != b: bad += 1; print('MISMATCH', n, len(a), len(b))
for piece in ('light', 'B', 'LL'):
    D = V.load('P_'+piece); root = V.prof_root(piece)
    for path, _ in D['leaves']:
        a = V.vertices(root+list(path), 3); b = V.vertices_bf(root+list(path), 3)
        if a != b: bad += 1; print('MISMATCH leaf', piece)
print('mismatches', bad)
