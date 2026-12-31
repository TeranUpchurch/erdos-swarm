"""Write a DIMACS CNF for a local structure test in the k-subsets of [2k], radius r around B = {0..k-1}.
mode 'two': two disjoint classes, B in neither, nbrs of B: class0 = (i -> k+i), class1 = (i -> k+pi(i)), pi of given cycle type on [k].
mode 'one': one class, B not in it, nbrs (i -> k+i), and the slice rho on {2..k-1} (B-{0,x}+{k+1,k+rho(x)} in class) of given type.
mode 'edge': B in class0, Y=B-a+b in class1 (a=k-1,b=k), T=B-a, w_t=k+1+t: B-t+w_t in class1 and Y-sigma(t)+w_t in class0,
  sigma a permutation of T (k-1 points, fixed points allowed) of given type; the ball includes B itself.
Full cliques: exactly one per class. Partial cliques (some member outside the ball): at most one. No dependencies.
usage: genpar.py mode k r type out.cnf"""
import sys, itertools, runpy
if sys.argv[1] in ("lsq", "lq", "cyc", "cl", "cg"):
    sys.argv[0] = __file__.replace("genpar", {"lsq": "genlsq", "lq": "genlq", "cyc": "gencyc", "cl": "gencl", "cg": "gencg"}[sys.argv[1]])
    runpy.run_path(sys.argv[0], run_name="__main__"); sys.exit(0)
mode, k, r, ty, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], sys.argv[5]
ct = [int(a) for a in ty.split(',')]; n = 2 * k
nc = 1 if mode == 'one' else 2
perm = {}; s = 2 if mode == 'one' else 0
for L in ct:
    for j in range(L): perm[s + j] = s + (j + 1) % L
    s += L
assert s == (k - 1 if mode == 'edge' else k) and min(ct) >= (1 if mode == 'edge' else 2)
B = frozenset(range(k)); Bc = list(range(k, n)); full = frozenset(range(n))
verts = []
for j in range(0 if mode == 'edge' else 1, r + 1):
    for R in itertools.combinations(range(k), j):
        for A in itertools.combinations(Bc, j): verts.append((B - set(R)) | set(A))
idx = {v: i for i, v in enumerate(verts)}
nv = [len(verts) * nc]
def var(v, c): return idx[v] * nc + c + 1
def new():
    nv[0] += 1; return nv[0]
clauses = []
def amo(l):
    if len(l) <= 1: return
    if len(l) <= 6:
        for a in range(len(l)):
            for b in range(a + 1, len(l)): clauses.append((-l[a], -l[b]))
        return
    s = [new() for _ in range(len(l) - 1)]
    clauses.append((-l[0], s[0]))
    for i in range(1, len(l) - 1):
        clauses.append((-l[i], s[i])); clauses.append((-s[i - 1], s[i])); clauses.append((-l[i], -s[i - 1]))
    clauses.append((-l[-1], -s[-1]))
if nc == 2:
    for v in verts: clauses.append((-var(v, 0), -var(v, 1)))
seen = set()
for v in verts:
    for x in v:
        T = v - {x}
        if ('T', T) not in seen: seen.add(('T', T))
    for y in full - v:
        U = v | {y}
        if ('U', U) not in seen: seen.add(('U', U))
for kind, st in seen:
    mem = [st | {z} for z in full - st] if kind == 'T' else [st - {z} for z in st]
    full_in = all(m in idx or m == B for m in mem)
    inb = [m for m in mem if m in idx]
    for c in range(nc):
        lits = [var(m, c) for m in inb]
        amo(lits)
        if full_in: clauses.append(tuple(lits))
if mode == 'edge':
    a, b = k - 1, k; T = B - {a}
    clauses.append((var(B, 0),)); clauses.append((var((B - {a}) | {b}, 1),))
    for t in range(k - 1):
        clauses.append((var((T - {t}) | {a, k + 1 + t}, 1),)); clauses.append((var((T - {perm[t]}) | {b, k + 1 + t}, 0),))
else:
    for i in range(k): clauses.append((var((B - {i}) | {k + i}, 0),))
if mode == 'two':
    for i in range(k): clauses.append((var((B - {i}) | {k + perm[i]}, 1),))
elif mode == 'one':
    for x, j in perm.items(): clauses.append((var((B - {0, x}) | {k + 1, k + j}, 0),))
with open(out, 'w') as f:
    f.write(f"p cnf {nv[0]} {len(clauses)}\n")
    for cl in clauses: f.write(' '.join(map(str, cl)) + ' 0\n')
base = {'two': k, 'one': k - 2, 'edge': k - 1}[mode]
par = 'even' if (len(ct) - base) % 2 == 0 else 'odd'
print(f"mode={mode} k={k} r={r} type={ty} ({par}) verts={len(verts)} vars={nv[0]} clauses={len(clauses)}")
