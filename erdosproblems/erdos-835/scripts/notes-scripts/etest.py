"""Edge lemma E (local): X={0..k-1} in class0, Y=X-a+b in class1 (a=k-1, b=k), T={0..k-2}, W={k+1..2k-1}, w_t=k+1+t.
Fix psi_X(t)=w_t (T-t+a+w_t in class1) and phi_Y(sigma(t))=w_t (T-sigma(t)+b+w_t in class0). Claim: sigma odd on T (k-1 points).
usage: etest.py k r type"""
import sys, itertools, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
k=int(sys.argv[1]); r=int(sys.argv[2]); ct=[int(x) for x in sys.argv[3].split(',')]; n=2*k
assert sum(ct)==k-1 and min(ct)>=1
sig={}; s=0
for L in ct:
    for j in range(L): sig[s+j]=s+(j+1)%L
    s+=L
X0=frozenset(range(k)); a=k-1; b=k; T=frozenset(range(k-1)); full=frozenset(range(n)); Xc=list(range(k,n))
verts=[]
for j in range(0,r+1):
    for R in itertools.combinations(range(k),j):
        for A in itertools.combinations(Xc,j): verts.append((X0-set(R))|set(A))
idx={v:i for i,v in enumerate(verts)}; pool=IDPool(); V=lambda v,c: pool.id((idx[v],c)); S=Cadical153()
for v in verts: S.add_clause([-V(v,0),-V(v,1)])
cl=set()
for v in verts:
    for x in v: cl.add(('T',v-{x}))
    for y in full-v: cl.add(('U',v|{y}))
for kind,st in cl:
    mem=[st|{z} for z in full-st] if kind=='T' else [st-{z} for z in st]
    full_in=all(m in idx for m in mem); lits0=[m for m in mem if m in idx]
    for c in range(2):
        lits=[V(m,c) for m in lits0]
        if full_in:
            for c2 in CardEnc.equals(lits,1,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause(c2)
        elif len(lits)>1:
            for c2 in CardEnc.atmost(lits,1,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause(c2)
S.add_clause([V(X0,0)]); Y=(X0-{a})|{b}; S.add_clause([V(Y,1)])
for t in range(k-1):
    S.add_clause([V((T-{t})|{a,k+1+t},1)]); S.add_clause([V((T-{sig[t]})|{b,k+1+t},0)])
t0=time.time(); res=S.solve()
par='odd' if (k-1-len(ct))%2==1 else 'even'
print(f"E k={k} r={r} sigma={sys.argv[3]} ({par}) verts={len(verts)}:",'SAT' if res else 'UNSAT',f"{time.time()-t0:.1f}s",flush=True)
