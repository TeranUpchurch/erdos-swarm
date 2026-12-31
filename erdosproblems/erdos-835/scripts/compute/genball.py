"""DIMACS benchmark: proper (k+1)-colouring of the radius-r ball of J(2k,k) around B={0..k-1}.
Full cliques (all k+1 members in the ball) must be rainbow; partial cliques proper.
Exactly-one per vertex; at-most-one via sequential counter (linear size).
Symmetry breaking: c(B)=0, row 0 of L_B is 1..k, column y0=k of L_B sorted.
usage: genball.py k r out.cnf [comp] [rows=a] [cols=b]  (rows/cols restrict the outermost shell)
"""
import sys, itertools

k = int(sys.argv[1]); r = int(sys.argv[2]); OUT = sys.argv[3]; COMP = 'comp' in sys.argv[4:]
RA = next((int(a[5:]) for a in sys.argv[4:] if a.startswith('rows=')), k)   # outer shell: removed elements from rows < RA
CB = next((int(a[5:]) for a in sys.argv[4:] if a.startswith('cols=')), k)   # outer shell: added elements from first CB columns
p = k + 1; n = 2 * k
Bset = frozenset(range(k)); Bc = list(range(k, n)); full = frozenset(range(n))
verts = []
for j in range(r + 1):
    for R in itertools.combinations(range(k) if j < r else range(RA), j):
        for A in itertools.combinations(Bc if j < r else Bc[:CB], j):
            verts.append((Bset - set(R)) | set(A))
idx = {v: i for i, v in enumerate(verts)}
nv = 0
def new():
    global nv
    nv += 1
    return nv
base = nv + 1
nv = len(verts) * p
X = lambda v, c: idx[v] * p + c + 1
out = open(OUT + '.body', 'w')
ncl = 0
def clause(c):
    global ncl
    out.write(' '.join(map(str, c)) + ' 0\n'); ncl += 1
def amo(lits):
    if len(lits) <= 4:
        for a in range(len(lits)):
            for b in range(a + 1, len(lits)):
                clause([-lits[a], -lits[b]])
        return
    s = [new() for _ in range(len(lits) - 1)]
    clause([-lits[0], s[0]])
    for i in range(1, len(lits) - 1):
        clause([-lits[i], s[i]]); clause([-s[i - 1], s[i]]); clause([-lits[i], -s[i - 1]])
    clause([-lits[-1], -s[-1]])
for v in verts:
    lits = [X(v, c) for c in range(p)]
    clause(lits); amo(lits)
seen = set(); nfull = 0
for v in verts:
    cands = [('T', v - {x}) for x in v] + [('U', v | {y}) for y in full - v]
    for key in cands:
        if key in seen: continue
        seen.add(key)
        kind, s = key
        mem = [s | {z} for z in full - s] if kind == 'T' else [s - {z} for z in s]
        inb = [m for m in mem if m in idx]
        if len(inb) < 2: continue
        isfull = len(inb) == p
        nfull += isfull
        for c in range(p):
            lits = [X(m, c) for m in inb]
            if isfull: clause(lits)
            amo(lits)
if COMP:
    for v in verts:
        w = full - v
        if w in idx and idx[w] > idx[v]:
            for c in range(p):
                clause([-X(v, c), X(w, c)]); clause([X(v, c), -X(w, c)])
clause([X(Bset, 0)])
for j, y in enumerate(Bc):
    clause([X((Bset - {0}) | {y}, j + 1)])
for i in range(k):
    clause([X((Bset - {i}) | {k}, i + 1)])
out.close()
with open(OUT, 'w') as f:
    f.write(f"c bench-b k={k} r={r} comp={COMP} verts={len(verts)} fullcliques={nfull}\n")
    f.write(f"p cnf {nv} {ncl}\n")
    with open(OUT + '.body') as g:
        for line in g: f.write(line)
import os; os.remove(OUT + '.body')
print(f"wrote {OUT}: k={k} r={r} rows={RA} cols={CB} verts={len(verts)} fullcliques={nfull} vars={nv} clauses={ncl}")
