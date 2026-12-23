import itertools, sys
from collections import defaultdict

def coeffs(roots):
    c = [1]
    for r in roots:
        n = [0]*(len(c)+1)
        for i,a in enumerate(c):
            n[i] += a
            n[i+1] -= r*a
        c = n
    return c

d = int(sys.argv[1]); R = int(sys.argv[2])
groups = defaultdict(dict)
for roots in itertools.combinations_with_replacement(range(-R, R+1), d):
    s = sum(roots)
    if not (0 <= s < d):  # translation normalisation
        continue
    c = coeffs(roots)
    key = tuple(c[:-1]); const = c[-1]
    rep = len(set(roots)) < d
    old = groups[key].get(const)
    groups[key][const] = (old or False) or rep

best = []
for key, cd in groups.items():
    if len(cd) < 3: continue
    cs = sorted(cd)
    S = set(cs)
    # longest AP
    for i in range(len(cs)):
        for j in range(i+1, len(cs)):
            delta = cs[j]-cs[i]
            if cs[i]-delta in S: continue
            L = 1; x = cs[i]; hasrep = cd[x]
            while x+delta in S:
                x += delta; L += 1; hasrep = hasrep or cd[x]
            if L >= 3:
                best.append((L, hasrep, delta, key, cs[i]))
best.sort(reverse=True)
for b in best[:25]:
    print(b)
