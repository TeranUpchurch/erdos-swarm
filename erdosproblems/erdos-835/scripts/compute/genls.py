"""Dependency-free DIMACS writer: partition the 4-subsets of [v] into p=v-3 classes so that every 3-subset's p supersets get
distinct classes (each class is then an SQS(v)). Symmetry breaking: class(012z)=z-3; class(013z)=pi(z)-3 for a derangement pi of
{4..v-1} of a given cycle type (cube). usage: genls.py v cube_index out.cnf   (cube_index -1 = no pi fixing; 'count' prints #cubes)"""
import sys, itertools
def parts(n, m=2):
    if n == 0: yield []; return
    for a in range(m, n + 1):
        for rest in parts(n - a, a): yield [a] + rest
v = int(sys.argv[1]); p = v - 3
cubes = list(parts(v - 4))
if sys.argv[2] == 'count': print(len(cubes)); sys.exit()
ci = int(sys.argv[2]); out = sys.argv[3]
V = list(itertools.combinations(range(v), 4)); idx = {s: i for i, s in enumerate(V)}
nv = [len(V) * p]
X = lambda s, c: idx[s] * p + c + 1
cls = []
def amo(lits):  # sequential counter
    n = len(lits)
    if n <= 4:
        for a in range(n):
            for b in range(a + 1, n): cls.append([-lits[a], -lits[b]])
        return
    s = list(range(nv[0] + 1, nv[0] + n)); nv[0] += n - 1
    cls.append([-lits[0], s[0]])
    for i in range(1, n - 1):
        cls.append([-lits[i], s[i]]); cls.append([-s[i - 1], s[i]]); cls.append([-lits[i], -s[i - 1]])
    cls.append([-lits[n - 1], -s[n - 2]])
def exactly_one(lits): cls.append(list(lits)); amo(lits)
for s in V: exactly_one([X(s, c) for c in range(p)])
for T in itertools.combinations(range(v), 3):
    sup = [tuple(sorted(T + (z,))) for z in range(v) if z not in T]
    for c in range(p): exactly_one([X(s, c) for s in sup])
# implied: each pair lies in (v-2)/2 blocks of each class -> at-least via exactly-one already; skip
for z in range(3, v): cls.append([X((0, 1, 2, z), z - 3)])
if ci >= 0:
    pts = list(range(4, v)); pi = {}; i = 0
    for L in cubes[ci]:
        cyc = pts[i:i + L]; i += L
        for j in range(L): pi[cyc[j]] = cyc[(j + 1) % L]
    for z in pts: cls.append([X((0, 1, 3, z), pi[z] - 3)])
with open(out, 'w') as f:
    f.write(f"p cnf {nv[0]} {len(cls)}\n")
    for c in cls: f.write(' '.join(map(str, c)) + ' 0\n')
print(f"v={v} cube={ci} {cubes[ci] if ci>=0 else '-'} vars={nv[0]} clauses={len(cls)}")
