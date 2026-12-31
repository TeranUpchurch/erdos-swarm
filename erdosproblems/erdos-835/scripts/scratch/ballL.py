"""Radius-2 ball with the Latin square fixed to a group table. usage: ballL.py k group(cyc|el2) mode(full|nopartial) timeout_s"""
import sys, itertools, time, threading
from pysat.solvers import Cadical153
from pysat.formula import IDPool
k=int(sys.argv[1]); grp=sys.argv[2]; mode=sys.argv[3]; tmo=float(sys.argv[4]); p=k+1; n=2*k
B=frozenset(range(k)); Bc=list(range(k,n)); full=frozenset(range(n))
op=(lambda a,b:(a+b)%k) if grp=='cyc' else (lambda a,b:a^b)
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
    if mode=='nopartial' and not isfull: continue
    for c in range(p):
        lits=[X(m,c) for m in inb]
        for a in range(len(lits)):
            for b in range(a+1,len(lits)): S.add_clause([-lits[a],-lits[b]])
        if isfull: S.add_clause(lits)
S.add_clause([X(B,0)])
for x in range(k):
    for j,y in enumerate(Bc): S.add_clause([X((B-{x})|{y},1+op(x,j))])
timer=threading.Timer(tmo,S.interrupt); timer.start(); t=time.time()
r=S.solve_limited(expect_interrupt=True); timer.cancel()
print(k,grp,mode,{True:'SAT',False:'UNSAT',None:'TIMEOUT'}[r],f"{time.time()-t:.0f}s",flush=True)
