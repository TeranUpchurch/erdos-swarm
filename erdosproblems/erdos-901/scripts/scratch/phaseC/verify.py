import numpy as np, itertools
from common import *
def nonbipartite_ok(n,H):
    for lo in range(0,2**(n-1),2**20):
        c=np.arange(lo,min(lo+2**20,2**(n-1)),dtype=np.int64); ok=np.ones(len(c),bool)
        for e in H:
            m=sum(1<<v for v in e); t=c&m; ok&=(t!=0)&(t!=m)
        if ok.any(): return False,int(c[ok][0])
    return True,None
FANO=[(0,1,3),(1,2,4),(2,3,5),(3,4,6),(0,4,5),(1,5,6),(0,2,6)]
E=[(0,1),(2,3),(4,5),(6,7),(8,9)]
bad,S,A=setup(E,10); st,v,bd,sol=solve(A,True,200)
G=[[j+7 for j in range(10) if S[s]>>j&1] for s in sol]
H=[list(L)+[a+7,b+7] for L in FANO for a,b in E]+G
print(len(H),len(set(tuple(sorted(e)) for e in H)),nonbipartite_ok(17,H), "drop one edge:",nonbipartite_ok(17,H[:-1])[0])
