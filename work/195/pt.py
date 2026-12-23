"""Point-level SAT: total order on [-M,M], no monotone 4-AP, and any x with den*|x| >= num*|y|+add
(|y|>=|w|) does not lie between y and w (two-sided) / comes after y (one-sided)."""
import sys,time
from pysat.solvers import Cadical153
def run(M,num,den=1,add=0,mode='two',show=False,extra=None):
    X=sorted(range(-M,M+1),key=lambda x:(abs(x),x)); n=len(X); ix={x:i for i,x in enumerate(X)}
    s=Cadical153(); c=0; L=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i): c+=1; L[i][j]=c; L[j][i]=-c
    t0=time.time()
    s.add_clause([L[ix[0]][ix[1]]])
    for i in range(n):
        for j in range(i):
            for k in range(j):
                a,b,d=L[i][j],L[j][k],L[k][i]
                s.add_clause([a,b,d]); s.add_clause([-a,-b,-d])
    for l in range(n):
        for i in range(l):
            if den*abs(X[l])<num*abs(X[i])+add: continue
            if mode=='one': s.add_clause([L[i][l]]); continue
            for j in range(i):
                s.add_clause([-L[i][l],-L[l][j]]); s.add_clause([-L[j][l],-L[l][i]])
    for d in range(1,2*M//3+1):
        for a in range(-M,M-3*d+1):
            t=[ix[a+e*d] for e in range(4)]; ls=[L[p][q] for p,q in zip(t,t[1:])]
            s.add_clause(ls); s.add_clause([-l for l in ls])
    if extra: extra(s,L,ix)
    t1=time.time(); r=s.solve(); print((M,num,den,add,mode),r,'build',round(t1-t0,1),'solve',round(time.time()-t1,1),flush=True)
    if r:
        m=s.get_model(); v=lambda l:m[abs(l)-1]*l>0
        o=[X[i] for i in sorted(range(n),key=lambda i:sum(v(L[j][i]) for j in range(n) if j!=i))]
        if show: print(o)
        return o
    return None
if __name__=='__main__':
    num,den,add=map(int,sys.argv[1:4])
    for M in map(int,sys.argv[4:]):
        if run(M,num,den,add) is None: break
