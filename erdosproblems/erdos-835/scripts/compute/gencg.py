"""Cyclic large set of S(t,t+1,p+t): points Z_p + t fixed points F, x -> x+1 fixing F.  One Steiner system S meets
every translation orbit of (t+1)-sets exactly once (so S, S+1, ..., S+p-1 partition all (t+1)-sets).
This is what an order-p automorphism (p-cycle + p-2 fixed points) of a p-colouring of J(2p-2,p-1) gives after
deriving at p-2-t fixed points.  WLOG (translation): {0} + F is a block.   usage: gencg.py cg p t out.cnf"""
import sys, itertools
p, t, out = int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]; v = p + t
g = lambda x: (x + 1) % p if x < p else x
K = list(itertools.combinations(range(v), t + 1)); idx = {q: i + 1 for i, q in enumerate(K)}; nv = [len(K)]; cls = []
def new():
    nv[0] += 1; return nv[0]
def eo(l):
    cls.append(list(l))
    if len(l) <= 5:
        for i in range(len(l)):
            for j in range(i + 1, len(l)): cls.append([-l[i], -l[j]])
        return
    s = [new() for _ in range(len(l) - 1)]
    cls.append([-l[0], s[0]])
    for i in range(1, len(l) - 1):
        cls.append([-l[i], s[i]]); cls.append([-s[i - 1], s[i]]); cls.append([-l[i], -s[i - 1]])
    cls.append([-l[-1], -s[-1]])
seen = set()
for q in K:
    if q in seen: continue
    orb = []; r = q
    while r not in orb: orb.append(r); seen.add(r); r = tuple(sorted(map(g, r)))
    if len(orb) != p: continue   # (t+1)-sets inside F: impossible since |F| = t
    eo([idx[x] for x in orb])
for T in itertools.combinations(range(v), t): eo([idx[tuple(sorted(T + (z,)))] for z in range(v) if z not in T])
cls.append([idx[tuple(range(p, v)) and tuple(sorted((0,) + tuple(range(p, v))))]])
with open(out, 'w') as f:
    f.write(f"p cnf {nv[0]} {len(cls)}\n")
    for c in cls: f.write(' '.join(map(str, c)) + ' 0\n')
print('cg p', p, 't', t, 'vars', nv[0], 'clauses', len(cls))
