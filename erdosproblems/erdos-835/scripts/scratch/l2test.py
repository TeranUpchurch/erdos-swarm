"""Local test of Lemma L2: two disjoint 'designs' C,C' near a k-set B in neither, with phi_C = (i -> k+i) and
phi_C' = (i -> k+pi(i)), pi a derangement of given cycle type. Exactly-one per full clique, at-most-one per partial clique.
usage: l2test.py k r cycletype(e.g. 4,2) [timeout]"""
import sys, itertools, time, threading
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
k=int(sys.argv[1]); r=int(sys.argv[2]); ct=[int(a) for a in sys.argv[3].split(',')]; n=2*k
assert sum(ct)==k and min(ct)>=2
pi={}; s=0
for L in ct:
    for j in range(L): pi[s+j]=s+(j+1)%L
    s+=L
B=frozenset(range(k)); Bc=list(range(k,n)); full=frozenset(range(n))
verts=[]
for j in range(1,r+1):
    for R in itertools.combinations(range(k),j):
        for A in itertools.combinations(Bc,j): verts.append((B-set(R))|set(A))
idx={v:i for i,v in enumerate(verts)}; pool=IDPool(); X=lambda v,c: pool.id((idx[v],c)); S=Cadical153()
for v in verts: S.add_clause([-X(v,0),-X(v,1)])
cl=set()
for v in verts:
    for x in v: cl.add(('T',v-{x}))
    for y in full-v: cl.add(('U',v|{y}))
for kind,st in cl:
    mem=[st|{z} for z in full-st] if kind=='T' else [st-{z} for z in st]
    full_in = all(m in idx or m==B for m in mem)
    inb=[m for m in mem if m in idx]
    for c in range(2):
        lits=[X(m,c) for m in inb]
        if full_in:
            for c2 in CardEnc.equals(lits,1,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause(c2)
        elif len(lits)>1:
            for c2 in CardEnc.atmost(lits,1,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause(c2)
for i in range(k):
    S.add_clause([X((B-{i})|{k+i},0)]); S.add_clause([X((B-{i})|{k+pi[i]},1)])
to=float(sys.argv[4]) if len(sys.argv)>4 else 1e9
tm=threading.Timer(to,S.interrupt); tm.start(); t=time.time(); res=S.solve_limited(expect_interrupt=True); tm.cancel()
par='even' if (k-len(ct))%2==0 else 'odd'
print(f"k={k} r={r} pi={sys.argv[3]} ({par}) verts={len(verts)}:",{True:'SAT',False:'UNSAT',None:'TIMEOUT'}[res],f"{time.time()-t:.1f}s",flush=True)
