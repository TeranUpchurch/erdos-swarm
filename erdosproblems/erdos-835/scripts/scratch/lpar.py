"""Local parity: for designs C,C' (copies of one S(k-1,k,2k)) and k-set B in neither, s_B = sgn(phi_{C'}^{-1} phi_C) on B,
where phi_C(x)=y iff B-x+y in C. Compare with global parity sgn(sigma) and disjointness. usage: lpar.py k samples"""
import sys, itertools, random
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
k=int(sys.argv[1]); N=int(sys.argv[2]); n=2*k
V=list(itertools.combinations(range(n),k)); pool=IDPool(); S=Cadical153()
for T in itertools.combinations(range(n),k-1):
    l=[pool.id(tuple(sorted(T+(z,)))) for z in range(n) if z not in T]
    for cl in CardEnc.equals(l,1,vpool=pool,encoding=EncType.seqcounter).clauses: S.add_clause(cl)
assert S.solve(); m=set(S.get_model())
C=frozenset(frozenset(s) for s in V if pool.id(s) in m)
allB=[frozenset(s) for s in V]
def sgnperm(p):  # p dict on a finite set
    s=1; seen=set()
    for i in p:
        if i in seen: continue
        j=i; L=0
        while j not in seen: seen.add(j); j=p[j]; L+=1
        if L%2==0: s=-s
    return s
def phi(D,B):
    out={}
    for x in B:
        for y in range(n):
            if y not in B and (B-{x})|{y} in D: out[x]=y
    return out
def sg(p):
    return sgnperm({i:p[i] for i in range(n)})
random.seed(2); stat={}
for it in range(N):
    p=list(range(n)); random.shuffle(p); q=list(range(n)); random.shuffle(q)
    D1=frozenset(frozenset(p[x] for x in b) for b in C); D2=frozenset(frozenset(q[x] for x in b) for b in C)
    common=len(D1&D2); rel=sg(p)*sg(q)
    for B in random.sample(allB,40):
        if B in D1 or B in D2: continue
        f1=phi(D1,B); f2=phi(D2,B); inv2={y:x for x,y in f2.items()}
        s=sgnperm({x:inv2[f1[x]] for x in B})
        key=(common==0,rel,s); stat[key]=stat.get(key,0)+1
for key in sorted(stat): print('disjoint',key[0],'global_rel_parity',key[1],'local_sign',key[2],'count',stat[key])
