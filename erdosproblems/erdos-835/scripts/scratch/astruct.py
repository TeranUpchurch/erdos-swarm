"""A-structure at a (k-1)-set T in a (k+1)-colouring of J(2k,k): X=[k+1], colours [k-1].
A(u;{v,w}) in colours; fixed u: 1-factorization of K_{X-u}; fixed {v,w}: u -> A bijection X-{v,w} -> colours.
s(u,v) = sgn of bijection R^u_v: X-{u,v} -> colours, w -> A(u;v,w).
PU(F^u) <=> s(u,v)(-1)^{v+[u<v]} const in v.   E <=> s(u,v)=s(v,u).  Sample random A-structures, look for laws."""
import sys, itertools, random, collections
from pysat.solvers import Cadical153
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
def sgnmap(dom,f,cod):
    # sign of bijection between ordered lists
    p=[cod.index(f[d]) for d in dom]; s=1; p=list(p)
    for i in range(len(p)):
        while p[i]!=i:
            j=p[i]; p[i],p[j]=p[j],p[i]; s=-s
    return s
def sample(k,seed):
    X=list(range(k+1)); Cc=list(range(k-1)); pool=IDPool(); S=Cadical153()
    trip=[(u,e) for u in X for e in itertools.combinations([x for x in X if x!=u],2)]
    V=lambda u,e,c: pool.id((u,e,c))
    enc=lambda l: CardEnc.equals(l,1,vpool=pool,encoding=EncType.seqcounter if len(l)>6 else EncType.pairwise).clauses
    for u,e in trip:
        for cl in enc([V(u,e,c) for c in Cc]): S.add_clause(cl)
    for u in X:
        for v in X:
            if v==u: continue
            for c in Cc:
                for cl in enc([V(u,tuple(sorted((v,w))),c) for w in X if w not in (u,v)]): S.add_clause(cl)
    for e in itertools.combinations(X,2):
        for c in Cc:
            for cl in enc([V(u,e,c) for u in X if u not in e]): S.add_clause(cl)
    rr=random.Random(seed); S.set_phases([(v if rr.random()<0.2 else -v) for v in range(1,pool.top+1)])
    assert S.solve(); m=set(l for l in S.get_model() if l>0)
    A={}
    for u,e in trip:
        for c in Cc:
            if V(u,e,c) in m: A[(u,e)]=c
    return A
def signs(k,A):
    X=list(range(k+1)); Cc=list(range(k-1)); s={}
    for u in X:
        for v in X:
            if u==v: continue
            dom=[w for w in X if w not in (u,v)]
            s[(u,v)]=sgnmap(dom,{w:A[(u,tuple(sorted((v,w))))] for w in dom},Cc)
    return s
k=int(sys.argv[1]); N=int(sys.argv[2]); X=list(range(k+1))
st=collections.Counter()
for sd in range(N):
    A=sample(k,sd); s=signs(k,A)
    npu=sum(1 for u in X if len({s[(u,v)]*(-1)**(v+(u<v)) for v in X if v!=u})==1)
    nE=sum(1 for u,v in itertools.combinations(X,2) if s[(u,v)]==s[(v,u)])
    tot=1
    for x in s.values(): tot*=x
    # candidate law: product over u of prod_v g^u(v)
    st[(npu,nE,tot)]+=1
print('k',k,'(#PU factorizations of k+1, #E-pairs of',(k+1)*k//2,', prod all s):',sorted(st.items()))
