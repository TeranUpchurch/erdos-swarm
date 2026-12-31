"""Cyclic large set of SQS(v): points Z_p + 3 fixed (p=v-3); one SQS(v) S meeting every orbit of x->x+1 exactly once
(then S and its p translates partition all 4-sets).  usage: gencyc.py cyc v variant out.cnf"""
import sys, itertools
v, out = int(sys.argv[2]), sys.argv[4]; p = v - 3; pts = list(range(v))
g = lambda x: (x + 1) % p if x < p else x
Q4 = list(itertools.combinations(pts, 4)); idx = {Q: i + 1 for i, Q in enumerate(Q4)}; nv = [len(Q4)]; cls = []
def new():
    nv[0] += 1; return nv[0]
def eo(l):
    cls.append(list(l))
    if len(l) <= 6:
        for i in range(len(l)):
            for j in range(i + 1, len(l)): cls.append([-l[i], -l[j]])
        return
    s = [new() for _ in range(len(l) - 1)]
    cls.append([-l[0], s[0]])
    for i in range(1, len(l) - 1):
        cls.append([-l[i], s[i]]); cls.append([-s[i - 1], s[i]]); cls.append([-l[i], -s[i - 1]])
    cls.append([-l[-1], -s[-1]])
seen = set()
for Q in Q4:
    if Q in seen: continue
    orb = []; R = Q
    for _ in range(p): orb.append(R); seen.add(R); R = tuple(sorted(map(g, R)))
    eo([idx[R] for R in orb])
for T in itertools.combinations(pts, 3): eo([idx[tuple(sorted(T + (z,)))] for z in pts if z not in T])
cls.append([idx[(p, p + 1, p + 2, 0) if False else tuple(sorted((0, p, p + 1, p + 2)))]])  # wlog {0,A,B,C} in S
with open(out, 'w') as f:
    f.write(f"p cnf {nv[0]} {len(cls)}\n")
    for c in cls: f.write(' '.join(map(str, c)) + ' 0\n')
print('cyc v', v, 'vars', nv[0], 'clauses', len(cls))
