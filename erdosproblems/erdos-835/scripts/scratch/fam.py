"""k=?, radius 2: test which constraint families are needed. usage: fam.py k mode ; mode: full|nopartial|noB|noBbar"""
import sys, itertools, time
from pysat.solvers import Cadical153
from pysat.formula import IDPool
k=int(sys.argv[1]); mode=sys.argv[2]; p=k+1; n=2*k
B=frozenset(range(k)); Bc=list(range(k,n)); full=frozenset(range(n))
verts=[]
for j in range(3):
    for R in itertools.combinations(range(k),j):
        for A in itertools.combinations(Bc,j): verts.append((B-set(R))|set(A))
idx={v:i for i,v in enumerate(verts)}
pool=IDPool(); X=lambda v,c: pool.id((idx[v],c)); S=Cadical153()
for v in verts:
    S.add_clause([X(v,c) for c in range(p)])
    for a in range(p):
        for b in range(a+1,p): S.add_clause([-X(v,a),-X(v,b)])
cl=set()
for v in verts:
    for x in v: cl.add(('T',v-{x}))
    for y in full-v: cl.add(('U',v|{y}))
for kind,s in cl:
    mem=[s|{z} for z in full-s] if kind=='T' else [s-{z} for z in s]
    inb=[m for m in mem if m in idx]; isfull=len(inb)==p
    out=len(s-B)
    if mode in ('nopartial','np_noa','np_nob') and not isfull: continue
    # T-cliques with 2 missing from B and 1 outside = family (a); U with 1 missing,2 outside = (b)
    if mode in ('noa','np_noa') and kind=='T' and len(B-s)==2 and out==1: continue
    if mode in ('nob','np_nob') and kind=='U' and len(B-s)==1 and out==2: continue
    for c in range(p):
        lits=[X(m,c) for m in inb]
        for a in range(len(lits)):
            for b in range(a+1,len(lits)): S.add_clause([-lits[a],-lits[b]])
        if isfull: S.add_clause(lits)
S.add_clause([X(B,0)])
for j,y in enumerate(Bc): S.add_clause([X((B-{0})|{y},j+1)])
for i in range(k): S.add_clause([X((B-{i})|{k},i+1)])
t=time.time(); print(k,mode,"SAT" if S.solve() else "UNSAT",f"{time.time()-t:.1f}s",flush=True)
