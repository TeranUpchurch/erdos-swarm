"""DIMACS for a ball inside a large set of SQS(v) (v-3 pairwise disjoint SQS(v) partitioning all 4-sets).
4-sets Q with |Q & {0,1,2,3}| >= 4-r (r=4: everything). One colour per set; each triple star fully inside the ball
is rainbow (exactly one per colour), partial stars at most one per colour. Symmetry: star of {0,1,2} fixed {0,1,2,z} -> z-3.
Optional extra symmetry breaking 'sb': colour of {0,1,3,z} for the smallest free choices is lex-constrained (none by default).
usage: genlsq.py lsq v r variant out.cnf"""
import sys, itertools
v, r, variant, out = int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], sys.argv[5]
p = v - 3; Q0 = {0, 1, 2, 3}
K = int(variant[1:]) if variant.startswith('m') else p  # 'mK': only K disjoint SQS(v) (partial large set)
G = int(variant[1:]) if variant.startswith('g') else 0  # 'gM': all 4-sets meeting {0..M-1} (r ignored)
V = [Q for Q in itertools.combinations(range(v), 4) if (set(Q) & set(range(G)) if G else len(Q0 & set(Q)) >= 4 - r)]; idx = {Q: i for i, Q in enumerate(V)}
nv = [len(V) * K]; cls = []
def X(Q, c): return idx[Q] * K + c + 1
def new():
    nv[0] += 1; return nv[0]
def amo(l):
    if len(l) <= 1: return
    if len(l) <= 6:
        for i in range(len(l)):
            for j in range(i + 1, len(l)): cls.append([-l[i], -l[j]])
        return
    s = [new() for _ in range(len(l) - 1)]
    cls.append([-l[0], s[0]])
    for i in range(1, len(l) - 1):
        cls.append([-l[i], s[i]]); cls.append([-s[i - 1], s[i]]); cls.append([-l[i], -s[i - 1]])
    cls.append([-l[-1], -s[-1]])
for Q in V:
    l = [X(Q, c) for c in range(K)]
    if K == p: cls.append(l)
    amo(l)
for T in itertools.combinations(range(v), 3):
    inb = [Q for Q in (tuple(sorted(T + (z,))) for z in range(v) if z not in T) if Q in idx]
    if len(inb) < 2: continue
    full = len(inb) == p
    for c in range(K):
        l = [X(Q, c) for Q in inb]
        if full: cls.append(l)
        amo(l)
for c, z in enumerate(range(3, v)):
    if c < K: cls.append([X((0, 1, 2, z), c)])
with open(out, 'w') as f:
    f.write(f"p cnf {nv[0]} {len(cls)}\n")
    for c in cls: f.write(' '.join(map(str, c)) + ' 0\n')
print('lsq v', v, 'r', r, 'vars', nv[0], 'clauses', len(cls))
