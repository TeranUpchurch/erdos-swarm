"""Generic continuum version: cells = sign x log-scale pieces, APs that come within w of a cell boundary are ignored.
tiny cell = [-Z,Z] at centre. Any total order on cells + a twist per cell."""
import sys,time,itertools
import numpy as np
from pysat.solvers import Cadical153
def tuples(M,lo,bnds,Z,w):
    """bnds sorted boundaries (positive) from lo to M; returns set of cell tuples, cells: 0 tiny, i+1 -> +piece i, -(i+1) -> -piece i ; 99 ignore"""
    n=len(bnds)-1
    f=np.full(2*M+1,99); xs=np.arange(-M,M+1)
    f[np.abs(xs)<=Z]=0
    for i in range(n):
        f[(xs>=bnds[i]+w)&(xs<bnds[i+1]-w)]=i+1
        f[(-xs>=bnds[i]+w)&(-xs<bnds[i+1]-w)]=-(i+1)
    out=set()
    for d in range(1,2*M//3+1):
        a,b,c,e=f[:-3*d],f[d:-2*d],f[2*d:-d],f[3*d:]
        ok=(a!=99)&(b!=99)&(c!=99)&(e!=99)
        code=((a+50)*10**6+(b+50)*10**4+(c+50)*100+(e+50))[ok]
        out.update(np.unique(code).tolist())
    return [(t//10**6-50,t//10**4%100-50,t//100%100-50,t%100-50) for t in out],n
def solve(tup,n,extra=None,show=True,label='',names=None,twfree=True):
    cells=[c for c in range(-n,n+1)]
    s=Cadical153(); vid=[0]
    def new(): vid[0]+=1; return vid[0]
    L={}
    for i,j in itertools.combinations(cells,2): L[i,j]=new(); L[j,i]=-L[i,j]
    tw={c:new() for c in cells}
    for i,j,k in itertools.permutations(cells,3): s.add_clause([-L[i,j],-L[j,k],L[i,k]])
    for a,b,c,e in tup:
        if a==b==c or b==c==e: continue
        if a==b and c==e: s.add_clause([tw[a],tw[c]]); s.add_clause([-tw[a],-tw[c]]); continue
        ls=[L[p,q] for p,q in zip((a,b,c,e),(b,c,e)) if p!=q]
        s.add_clause(ls); s.add_clause([-l for l in ls])
    if extra: extra(s,L,tw)
    r=s.solve(); print(label,'cells',len(cells),'tuples',len(tup),r,flush=True)
    if r and show:
        md=s.get_model(); v=lambda l:md[abs(l)-1]*l>0
        o=sorted(cells,key=lambda i:sum(v(L[j,i]) for j in cells if j!=i))
        print(' '.join(str(i)+("'" if v(tw[i]) else '') for i in o))
    return r
if __name__=='__main__':
    M=1024;Z=1;w=4
    for name,fr in [('oct1',[1]),('oct2',[1,1.5]),('oct2g',[1,1.4142]),('oct3',[1,1.25,1.5]),('oct4',[1,1.25,1.5,1.75])]:
        b=sorted(int(f*2**k) for f in fr for k in range(5,10))+[1024]
        t,n=tuples(M,b[0],b,Z,w); solve(t,n,label=name)
    for rat in (2.5,3,3.5,4,5,6,8):
        b=[1024]
        while b[0]/rat>=28: b=[int(b[0]/rat)]+b
        t,n=tuples(M,b[0],b,Z,w); solve(t,n,label=f'ratio {rat} {b}')
        b2=sorted(set(b+[int((x*y)**.5) for x,y in zip(b,b[1:])]))
        t,n=tuples(M,b2[0],b2,Z,w); solve(t,n,label=f'ratio {rat} half {b2}')
