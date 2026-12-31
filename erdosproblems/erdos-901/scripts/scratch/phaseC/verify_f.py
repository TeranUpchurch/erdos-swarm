import numpy as np
def nonbipartite_ok(n,H):
    for lo in range(0,2**(n-1),2**20):
        c=np.arange(lo,min(lo+2**20,2**(n-1)),dtype=np.int64); ok=np.ones(len(c),bool)
        for e in H:
            m=sum(1<<v for v in e); t=c&m; ok&=(t!=0)&(t!=m)
        if ok.any(): return False,int(c[ok][0])
    return True,None
FANO=[(0,1,3),(1,2,4),(2,3,5),(3,4,6),(0,4,5),(1,5,6),(0,2,6)]
