"""Is the 'disjoint' graph on copies of S(k-1,k,2k) bipartite by permutation parity? usage: parity2.py k samples"""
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
C=frozenset(frozenset(s) for s in V if pool.id(s) in m); print('design blocks',len(C))
def sign(p):
    s=1; seen=[0]*n
    for i in range(n):
        if not seen[i]:
            j=i; L=0
            while not seen[j]: seen[j]=1; j=p[j]; L+=1
            if L%2==0: s=-s
    return s
random.seed(1); stat={}
for _ in range(N):
    p=list(range(n)); random.shuffle(p)
    C2=[frozenset(p[x] for x in b) for b in C]
    inter=sum(1 for b in C2 if b in C)
    key=(inter,sign(p)); stat[key]=stat.get(key,0)+1
for key in sorted(stat): print('common blocks',key[0],'parity',key[1],'count',stat[key])
