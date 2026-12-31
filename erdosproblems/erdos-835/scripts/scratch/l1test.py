"""Lemma L1': single design C, k-set B not in C, phi_C = (i -> k+i). For x0=0, x1=1 (y0 = phi(x1) = k+1):
rho(x) = j where B-{0,x}+{k+1, k+j} in C, a derangement of {2..k-1}. Claim: rho is odd.
Local test: radius-r ball, one class, prescribe rho of given cycle type on {2..k-1}. usage: l1test.py k r type [timeout]"""
import sys, itertools, time, threading
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
k=int(sys.argv[1]); r=int(sys.argv[2]); ct=[int(a) for a in sys.argv[3].split(',')]; n=2*k
assert sum(ct)==k-2 and min(ct)>=2
rho={}; s=2
for L in ct:
    for j in range(L): rho[s+j]=s+(j+1)%L
    s+=L
B=frozenset(range(k)); Bc=list(range(k,n)); full=frozenset(range(n))
verts=[]
for j in range(1,r+1):
    for R in itertools.combinations(range(k),j):
        for A in itertools.combinations(Bc,j): verts.append((B-set(R))|set(A))
idx={v:i for i,v in enumerate(verts)}; pool=IDPool(); X=lambda v: pool.id(idx[v]); S=Cadical153()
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
to=float(sys.argv[4]) if len(sys.argv)>4 else 1e9
tm=threading.Timer(to,S.interrupt); tm.start(); t=time.time(); res=S.solve_limited(expect_interrupt=True); tm.cancel()
par='even' if (k-2-len(ct))%2==0 else 'odd'
print(f"L1' k={k} r={r} rho={sys.argv[3]} ({par}) verts={len(verts)}:",{True:'SAT',False:'UNSAT',None:'TIMEOUT'}[res],f"{time.time()-t:.1f}s",flush=True)
