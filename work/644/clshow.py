# Show the cover found for a closing config in readable form. atoms: T_j (missing j), D_ij, U_i; prefix a: = part in A.
import sys
from cov import static
ATOMS = list(range(1, 15))
def name(s):
    m = [i+1 for i in range(4) if s >> i & 1]
    if len(m) == 3: return 'T%d' % (10-sum(m))
    if len(m) == 2: return 'D%d%d' % tuple(m)
    return 'U%d' % m[0]
def show(V, A, tl):
    n = 14; m = [A.get(s, 0) for s in ATOMS]+[V.get(s, 0)-A.get(s, 0) for s in ATOMS]; E = set()
    for i, s in enumerate(ATOMS):
        for j, u in enumerate(ATOMS):
            if s | u == 15: E.add(tuple(sorted((i, j)))); E.add((i, j+n))
    best = None
    for sd in range(3):
        r = static(m, sorted(E), 4, target=0, tl=tl, seed=sd)
        if best is None or r[0] < best[0]: best = r
    print('value', round(best[0], 4))
    rows = [[] for _ in range(4)]
    for a, S, x in best[1]:
        nm = ('a' if a < n else '') + name(ATOMS[a % n])
        print('  %-5s rows %s mass %.3f' % (nm, ''.join(str(j+1) for j in range(4) if S >> j & 1), x))
        for j in range(4):
            if S >> j & 1: rows[j].append(x)
    print('  loads', [round(sum(r), 3) for r in rows])
V = {1: 0.077, 2: 0.092, 3: 0.057, 4: 0.072, 5: 0.088, 6: 0.097, 7: 0.201, 8: 0.128, 9: 0.034, 10: 0.011, 11: 0.285, 12: 0.025, 13: 0.259, 14: 0.258}
A = {1: 0.077, 2: 0.053, 3: 0.036, 4: 0.036, 7: 0.025, 8: 0.057, 11: 0.055, 12: 0.013, 13: 0.044, 14: 0.073}
show(V, A, float(sys.argv[1]))
V = {3: 0.222, 6: 0.111, 7: 0.111, 11: 0.222, 13: 0.444, 14: 0.333}; A = {6: 0.111, 11: 0.111, 13: 0.111}
show(V, A, float(sys.argv[1]))
