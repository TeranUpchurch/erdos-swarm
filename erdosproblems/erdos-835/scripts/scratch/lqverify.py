"""Solve cyclic large set for k and independently verify all line conditions; also compute s(u,v) PU/E stats."""
import sys, itertools, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
k=int(sys.argv[1]); p=k+1; X=list(range(p)); C=list(range(k-1)); pool=IDPool(); cl=[]
E=lambda v,w:(min(v,w),max(v,w))
x=lambda u,v,w,c: pool.id((E((v-u)%p,(w-u)%p),c))
def eo(l): cl.extend(CardEnc.equals(l,1,vpool=pool,encoding=EncType.seqcounter).clauses)
for v,w in itertools.combinations(range(1,p),2): eo([x(0,v,w,c) for c in C])
for v in range(1,p):
    for c in C: eo([x(0,v,w,c) for w in range(1,p) if w!=v])
for v,w in itertools.combinations(X,2):
    for c in C: eo([x(u,v,w,c) for u in X if u not in (v,w)])
for w in range(2,k+1): cl.append([x(0,1,w,w-2)])
S=Cadical153(bootstrap_with=cl); t=time.time(); assert S.solve(); m=set(l for l in S.get_model() if l>0)
A={}
for u in X:
    for v,w in itertools.combinations([y for y in X if y!=u],2):
        cs=[c for c in C if x(u,v,w,c) in m]; assert len(cs)==1; A[(u,E(v,w))]=cs[0]
ok=True
for u in X:
    for v in X:
        if v!=u: ok&= sorted(A[(u,E(v,w))] for w in X if w not in (u,v))==C
for v,w in itertools.combinations(X,2): ok&= sorted(A[(u,E(v,w))] for u in X if u not in (v,w))==C
print('k',k,'cyclic large set found and verified:',ok, round(time.time()-t,1),'s')
def sg(perm):
    s=1; p_=list(perm)
    for i in range(len(p_)):
        while p_[i]!=i: j=p_[i]; p_[i],p_[j]=p_[j],p_[i]; s=-s
    return s
s={(u,v):sg([A[(u,E(v,w))] for w in X if w not in (u,v)]) for u in X for v in X if u!=v}
npu=sum(1 for u in X if len({s[(u,v)]*(-1)**(v+(u<v)) for v in X if v!=u})==1)
nE=sum(1 for u,v in itertools.combinations(X,2) if s[(u,v)]==s[(v,u)])
print('  PU factorizations:',npu,'of',p,' symmetric pairs (E):',nE,'of',p*k//2)
open(f'lq{k}_sol.txt','w').write(repr(A))
