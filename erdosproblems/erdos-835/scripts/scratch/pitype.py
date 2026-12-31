import sys, itertools, random
from collections import Counter
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
k=int(sys.argv[1]); N=int(sys.argv[2]); n=2*k
V=list(itertools.combinations(range(n),k)); pool=IDPool(); S=Cadical153()
for T in itertools.combinations(range(n),k-1):
    l=[pool.id(tuple(sorted(T+(z,)))) for z in range(n) if z not in T]
    for cl in CardEnc.equals(l,1,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause(cl)
assert S.solve(); m=set(S.get_model()); C=[frozenset(s) for s in V if pool.id(s) in m]
def phi(D,B):
    return {x:y for x in B for y in range(n) if y not in B and (B-{x})|{y} in D}
def ctype(p):
    seen=set(); t=[]
    for i in p:
        if i in seen: continue
        j=i; L=0
        while j not in seen: seen.add(j); j=p[j]; L+=1
        t.append(L)
    return tuple(sorted(t,reverse=True))
random.seed(5); piT=Counter(); rhoT=Counter(); got=0
Cs=frozenset(C)
while got<N:
    p=list(range(n)); random.shuffle(p); D=frozenset(frozenset(p[x] for x in b) for b in C)
    if D & Cs: continue
    got+=1
    for B in map(frozenset,random.sample(V,60)):
        if B in D or B in Cs: continue
        f=phi(Cs,B); g=phi(D,B); gi={y:x for x,y in g.items()}
        piT[ctype({x:gi[f[x]] for x in B})]+=1
        # rho transition for single design Cs: B'=B-x0+y0
        x0=min(B); y0=next(y for y in range(n) if y not in B and f[x0]!=y)
        x1={y:x for x,y in f.items()}[y0]
        Bp=(B-{x0})|{y0}; fp=phi(Cs,Bp); fi={y:x for x,y in f.items()}
        rho={x:fi[fp[x]] for x in B-{x0,x1}}
        rhoT[ctype(rho)]+=1
print('k',k,'pi types (disjoint pairs):',dict(piT)); print('rho types:',dict(rhoT))
