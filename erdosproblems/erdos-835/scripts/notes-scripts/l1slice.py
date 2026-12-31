"""L1' at k with radius-2 ball plus selected radius-3 slices. Slice R0 (3-subset of B): all k-sets containing B-R0 (within distance 3).
Slice A0 (3-subset of B^c): all k-sets X with X & B^c = A0 (distance 3).  usage: l1slice.py k type kind:i[,kind:i...] timeout
kind R or A, i = index of the 3-subset in itertools.combinations order; 'none' = radius 2 only."""
import sys, itertools, time, threading
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
k=int(sys.argv[1]); ct=[int(a) for a in sys.argv[2].split(',')]; sl=sys.argv[3]; to=float(sys.argv[4]); n=2*k
rho={}; s=2
for L in ct:
    for j in range(L): rho[s+j]=s+(j+1)%L
    s+=L
B=frozenset(range(k)); Bc=list(range(k,n)); full=frozenset(range(n))
verts=set()
for j in (1,2):
    for R in itertools.combinations(range(k),j):
        for A in itertools.combinations(Bc,j): verts.add((B-set(R))|set(A))
R3=list(itertools.combinations(range(k),3)); A3=list(itertools.combinations(Bc,3))
if sl!='none':
    for item in sl.split(','):
        kind,i=item.split(':'); i=int(i)
        if kind=='R':
            for A in A3: verts.add((B-set(R3[i]))|set(A))
        else:
            for R in R3: verts.add((B-set(R))|set(A3[i]))
verts=list(verts); idx={v:i for i,v in enumerate(verts)}; pool=IDPool(); X=lambda v: pool.id(idx[v]); S=Cadical153()
cl=set()
for v in verts:
    for x in v: cl.add(('T',v-{x}))
    for y in full-v: cl.add(('U',v|{y}))
for kind,st in cl:
    mem=[st|{z} for z in full-st] if kind=='T' else [st-{z} for z in st]
    full_in=all(m in idx or m==B for m in mem); lits=[X(m) for m in mem if m in idx]
    if full_in:
        for c2 in CardEnc.equals(lits,1,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause(c2)
    elif len(lits)>1:
        for c2 in CardEnc.atmost(lits,1,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause(c2)
for i in range(k): S.add_clause([X((B-{i})|{k+i})])
for x,j in rho.items(): S.add_clause([X((B-{0,x})|{k+1,k+j})])
t=time.time(); res=S.solve()
print(f"k={k} rho={sys.argv[2]} slices={sl} verts={len(verts)}:",'SAT' if res else 'UNSAT',f"{time.time()-t:.1f}s",flush=True)
