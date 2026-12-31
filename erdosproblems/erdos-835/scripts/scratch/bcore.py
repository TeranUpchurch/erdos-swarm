"""Minimal vertex core for the nc-class radius-r ball obstruction (no complement). Removing a vertex turns its cliques partial.
usage: bcore.py k r nc"""
import sys, itertools, time
from pysat.solvers import Cadical153
from pysat.formula import IDPool
k,r,nc=map(int,sys.argv[1:4]); n=2*k
B=frozenset(range(k)); Bc=list(range(k,n)); full=frozenset(range(n))
verts=[]
for j in range(r+1):
    for R in itertools.combinations(range(k),j):
        for A in itertools.combinations(Bc,j): verts.append((B-set(R))|set(A))
idx={v:i for i,v in enumerate(verts)}; pool=IDPool(); X=lambda v,c: pool.id(('x',idx[v],c)); Sel=lambda v: pool.id(('s',idx[v]))
S=Cadical153()
for v in verts:
    for c1 in range(nc):
        for c2 in range(c1+1,nc): S.add_clause([-X(v,c1),-X(v,c2)])
cl=set()
for v in verts:
    for x in v: cl.add(('T',v-{x}))
    for y in full-v: cl.add(('U',v|{y}))
for kind,s in cl:
    mem=[s|{z} for z in full-s] if kind=='T' else [s-{z} for z in s]
    inb=[m for m in mem if m in idx]
    for c in range(nc):
        lits=[X(m,c) for m in inb]
        for a in range(len(lits)):
            for b in range(a+1,len(lits)): S.add_clause([-lits[a],-lits[b]])
        if len(inb)==len(mem): S.add_clause(lits+[-Sel(m) for m in inb])
S.add_clause([X(B,0)])
if nc>=2:
    for i in range(k): S.add_clause([X((B-{i})|{k+i},1)])
cur=[v for v in verts]
assert not S.solve(assumptions=[Sel(v) for v in cur])
core=set(S.get_core()); cur=[v for v in cur if Sel(v) in core]; print('first core',len(cur),flush=True)
i=0
while i<len(cur):
    trial=cur[:i]+cur[i+1:]
    if not S.solve(assumptions=[Sel(v) for v in trial]):
        core=set(S.get_core()); cur=[v for v in trial if Sel(v) in core]
    else: i+=1
dist=lambda v: len(B-v)
from collections import Counter
print('minimal core',len(cur),'by distance',sorted(Counter(map(dist,cur)).items()),flush=True)
for v in sorted(cur,key=lambda v:(dist(v),sorted(v))): print(dist(v),sorted(B-v),sorted(v-B))
