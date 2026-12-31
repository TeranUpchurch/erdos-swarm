"""Minimal vertex core for the local L2 obstruction (two classes, B in neither, phi0=id, phi1=pi). Removing a vertex makes its cliques partial.
usage: l2core.py k r type"""
import sys, itertools
from collections import Counter
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
k=int(sys.argv[1]); r=int(sys.argv[2]); ct=[int(a) for a in sys.argv[3].split(',')]; n=2*k
pi={}; s=0
for L in ct:
    for j in range(L): pi[s+j]=s+(j+1)%L
    s+=L
B=frozenset(range(k)); Bc=list(range(k,n)); full=frozenset(range(n))
verts=[]
for j in range(1,r+1):
    for R in itertools.combinations(range(k),j):
        for A in itertools.combinations(Bc,j): verts.append((B-set(R))|set(A))
idx={v:i for i,v in enumerate(verts)}; pool=IDPool(); X=lambda v,c: pool.id(('x',idx[v],c)); Sel=lambda v: pool.id(('s',idx[v])); S=Cadical153()
for v in verts: S.add_clause([-X(v,0),-X(v,1)])
cl=set()
for v in verts:
    for x in v: cl.add(('T',v-{x}))
    for y in full-v: cl.add(('U',v|{y}))
for kind,st in cl:
    mem=[st|{z} for z in full-st] if kind=='T' else [st-{z} for z in st]
    full_in=all(m in idx or m==B for m in mem); inb=[m for m in mem if m in idx]
    for c in range(2):
        lits=[X(m,c) for m in inb]
        for a in range(len(lits)):
            for b in range(a+1,len(lits)): S.add_clause([-lits[a],-lits[b]])
        if full_in: S.add_clause(lits+[-Sel(m) for m in inb])
for i in range(k):
    S.add_clause([X((B-{i})|{k+i},0)]); S.add_clause([X((B-{i})|{k+pi[i]},1)])
cur=list(verts); assert not S.solve(assumptions=[Sel(v) for v in cur])
core=set(S.get_core()); cur=[v for v in cur if Sel(v) in core]; print('first core',len(cur),flush=True)
i=0
while i<len(cur):
    trial=cur[:i]+cur[i+1:]
    if not S.solve(assumptions=[Sel(v) for v in trial]): core=set(S.get_core()); cur=[v for v in trial if Sel(v) in core]
    else: i+=1
d=lambda v: len(B-v)
print('minimal core',len(cur),'by distance',sorted(Counter(map(d,cur)).items()))
for v in sorted(cur,key=lambda v:(d(v),sorted(B-v),sorted(v-B))): print(d(v),'out',sorted(B-v),'in',[y-k for y in sorted(v-B)])
