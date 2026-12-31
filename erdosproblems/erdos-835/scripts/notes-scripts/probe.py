"""Enumerate distinct L (m rows) admitting the radius-2 structure; report cycle types of row-pair perms.
usage: probe.py k m maxsol"""
import sys, itertools, subprocess
sys.argv = [sys.argv[0]] + sys.argv[1:]
k = int(sys.argv[1]); m = int(sys.argv[2]); maxsol = int(sys.argv[3])
src = open(__file__.replace('probe.py', 'loc.py')).read()
src = src.split('t = time.time()')[0]
sys.argv = ['loc.py', str(k), str(m)]
exec(src)
from collections import Counter
def cyc(perm):
    seen = set(); ct = []
    for i in range(len(perm)):
        if i in seen: continue
        j = i; l = 0
        while j not in seen:
            seen.add(j); j = perm[j]; l += 1
        ct.append(l)
    return tuple(sorted(ct))
stats = Counter(); n = 0
while n < maxsol and S.solve():
    mod = set(l for l in S.get_model() if l > 0)
    L = [[next(s for s in range(1, p) if Lv(x, y, s) in mod) for y in C] for x in R]
    n += 1
    types = []
    for a, b in itertools.combinations(R, 2):
        # sigma: column y -> column where row b has symbol L[a][y]
        pos_b = {L[b][y]: y for y in C}
        sigma = [pos_b[L[a][y]] for y in C]
        types.append(cyc(sigma))
    stats[tuple(sorted(Counter(types).items()))] += 1
    S.add_clause([-Lv(x, y, L[x][y]) for x in R for y in C])
print(f"k={k} m={m} solutions(L)={n}")
for t, c in stats.most_common(20):
    print(c, t)
