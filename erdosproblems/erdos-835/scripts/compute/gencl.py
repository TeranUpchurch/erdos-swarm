"""Cyclic large set of STS(w): points Z_p + {B,C} (p = w-2), x -> x+1 fixing B, C.  One STS T meets every
translation orbit of triples exactly once (then T and its translates partition all triples).
Necessary for a cyclic large set of SQS(w+1) (derive at the third fixed point).
WLOG (translations): {0,B,C} in T.  Cube Y: block {1,B,Y} in T (multiplier 1/Y maps cube Y to cube 1/Y,
so cubes Y in Z_p-{0,1}, one per pair {Y,1/Y}, cover every case).
usage: gencl.py cl w Y out.cnf   (Y = -1: no cube)"""
import sys, itertools
w, Y, out = int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]; p = w - 2; B, C = p, p + 1
g = lambda x: (x + 1) % p if x < p else x
T3 = list(itertools.combinations(range(w), 3)); idx = {t: i + 1 for i, t in enumerate(T3)}; nv = [len(T3)]; cls = []
def new():
    nv[0] += 1; return nv[0]
def eo(l):
    cls.append(list(l))
    s = [new() for _ in range(len(l) - 1)]
    cls.append([-l[0], s[0]])
    for i in range(1, len(l) - 1):
        cls.append([-l[i], s[i]]); cls.append([-s[i - 1], s[i]]); cls.append([-l[i], -s[i - 1]])
    cls.append([-l[-1], -s[-1]])
seen = set()
for t in T3:
    if t in seen: continue
    orb = []; r = t
    while r not in orb: orb.append(r); seen.add(r); r = tuple(sorted(map(g, r)))
    eo([idx[x] for x in orb])
for a, b in itertools.combinations(range(w), 2): eo([idx[tuple(sorted((a, b, z)))] for z in range(w) if z not in (a, b)])
cls.append([idx[(0, B, C)]])
if Y >= 0: cls.append([idx[tuple(sorted((1, Y, B)))]])
with open(out, 'w') as f:
    f.write(f"p cnf {nv[0]} {len(cls)}\n")
    for c in cls: f.write(' '.join(map(str, c)) + ' 0\n')
print('cl w', w, 'Y', Y, 'vars', nv[0], 'clauses', len(cls))
