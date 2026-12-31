"""Minimal vertex core for local E (two classes). usage: ecore.py k r type"""
import sys, itertools
from collections import Counter
from pysat.solvers import Cadical153
from pysat.formula import IDPool
k=int(sys.argv[1]); r=int(sys.argv[2]); ct=[int(x) for x in sys.argv[3].split(',')]; n=2*k
sig={}; s=0
for L in ct:
    for j in range(L): sig[s+j]=s+(j+1)%L
    s+=L
X0=frozenset(range(k)); a=k-1; b=k; T=frozenset(range(k-1)); full=frozenset(range(n)); Xc=list(range(k,n))
verts=[]
for j in range(0,r+1):
    for R in itertools.combinations(range(k),j):
        for A in itertools.combinations(Xc,j): verts.append((X0-set(R))|set(A))
idx={v:i for i,v in enumerate(verts)}; pool=IDPool(); V=lambda v,c: pool.id(('x',idx[v],c)); Sel=lambda v: pool.id(('s',idx[v])); S=Cadical153()
for v in verts: S.add_clause([-V(v,0),-V(v,1)])
cl=set()
for v in verts:
    for x in v: cl.add(('T',v-{x}))
    for y in full-v: cl.add(('U',v|{y}))
for kind,st in cl:
    mem=[st|{z} for z in full-st] if kind=='T' else [st-{z} for z in st]
    full_in=all(m in idx for m in mem); inb=[m for m in mem if m in idx]
    for c in range(2):
        lits=[V(m,c) for m in inb]
        for i in range(len(lits)):
            for j in range(i+1,len(lits)): S.add_clause([-lits[i],-lits[j]])
        if full_in: S.add_clause(lits+[-Sel(m) for m in inb])
Y=(X0-{a})|{b}
units=[(X0,0),(Y,1)]+[((T-{t})|{a,k+1+t},1) for t in range(k-1)]+[((T-{sig[t]})|{b,k+1+t},0) for t in range(k-1)]
for v,c in units: S.add_clause([V(v,c)])
cur=list(verts); assert not S.solve(assumptions=[Sel(v) for v in cur])
core=set(S.get_core()); cur=[v for v in cur if Sel(v) in core]; print('first core',len(cur),flush=True)
i=0
while i<len(cur):
    trial=cur[:i]+cur[i+1:]
    if not S.solve(assumptions=[Sel(v) for v in trial]): core=set(S.get_core()); cur=[v for v in trial if Sel(v) in core]
    else: i+=1
d=lambda v: len(X0-v)
print('minimal core',len(cur),'by distance from X',sorted(Counter(map(d,cur)).items()), ' by |v&T|',sorted(Counter(len(v&T) for v in cur).items()))
for v in sorted(cur,key=lambda v:(d(v),sorted(X0-v),sorted(v-X0))): print(d(v),'out',sorted(X0-v),'in',sorted(v-X0))
