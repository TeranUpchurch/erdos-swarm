"""Cells may be merged into common layers (weak order), a layer carries one bit-tree order with a twist.
tuple (a,b,c,e) of cells is OK iff: no 3 consecutive in one layer is enough; 2+2 layers need opposite twist; otherwise layer order non monotone
(in-layer adjacent pair = wildcard)."""
import sys,itertools
from pysat.solvers import Cadical153
from gen import tuples
def solve(tup,cells,extra=None,show=True,label='',names=None,only_two=None):
    s=Cadical153(); vid=[0]
    def new(): vid[0]+=1; return vid[0]
    T=new(); s.add_clause([T])
    le={(i,j):(T if i==j else new()) for i in cells for j in cells}   # layer(i)<=layer(j)
    for i,j in itertools.combinations(cells,2): s.add_clause([le[i,j],le[j,i]])
    for i,j,k in itertools.permutations(cells,3): s.add_clause([-le[i,j],-le[j,k],le[i,k]])
    tw={c:new() for c in cells}
    for i,j in itertools.combinations(cells,2):
        e=[-le[i,j],-le[j,i]]; s.add_clause(e+[tw[i],-tw[j]]); s.add_clause(e+[-tw[i],tw[j]])
    for a,b,c,e in tup:
        if a==b==c or b==c==e: continue
        q=[(a,b),(b,c),(c,e)]
        for up in (0,1):
            # all steps weakly up: then need: three equal, or (2+2 with opposite twist)
            pre=[-(le[p] if up==0 else le[p[::-1]]) for p in q]
            rev=[(le[p[::-1]] if up==0 else le[p]) for p in q]  # given pre, true iff equal
            # allowed: (eq1&eq2) or (eq2&eq3) or (eq1&eq3&tw[a]!=tw[c])
            # => eq1 or eq2 ; eq1 or eq3 ; eq2 or eq3 ; (eq2 or tw differ)
            e1,e2,e3=rev
            s.add_clause(pre+[e1,e2]); s.add_clause(pre+[e1,e3]); s.add_clause(pre+[e2,e3])
            s.add_clause(pre+[e2,tw[a],tw[c]]); s.add_clause(pre+[e2,-tw[a],-tw[c]])
    if extra: extra(s,le,tw)
    r=s.solve(); print(label,'cells',len(cells),'tuples',len(tup),r,flush=True)
    if r and show:
        md=s.get_model(); v=lambda l:md[abs(l)-1]*l>0
        rk={i:sum(v(le[j,i]) for j in cells) for i in cells}
        nm=names or (lambda c:str(c))
        print('   ',' | '.join(' '.join(nm(i) for i in cells if rk[i]==x)+("'" if v(tw[[i for i in cells if rk[i]==x][0]]) else '') for x in sorted(set(rk.values()))))
    return r
def outward(n,D):
    """piece |i|>=max(|j|,|k|)+D not between j and k"""
    def e(s,le,tw):
        for l in range(-n,n+1):
            for i in range(-n,n+1):
                for j in range(-n,n+1):
                    if i!=j and abs(l)>=max(abs(i),abs(j))+D:
                        s.add_clause([-le[i,l],-le[l,j]])
    return e
if __name__=='__main__':
    M=1024;Z=1;w=4
    def go(name,b,D,w=w,Z=Z):
        t,n=tuples(M,b[0],b,Z,w); solve(t,list(range(-n,n+1)),extra=outward(n,D),label=f'{name} D={D} w={w} {b}')
    # generic (boundaries ignored) and exact (w=0)
    for w0,Z0 in ((4,1),(0,8)):
        print('== w',w0,'Z',Z0)
        for rat in (2,3,4,5,8):
            b=[1024]
            while b[0]/rat>=28: b=[int(b[0]/rat)]+b
            go(f'ratio {rat}',b,2,w0,Z0 if w0 else b[0]-1)
        for fr in ([1,1.5],[1,1.25,1.5],[1,1.25,1.5,1.75]):
            b=sorted(int(f*2**k) for f in fr for k in range(5,10))+[1024]
            go(f'oct{len(fr)}',b,2*len(fr)+1,w0,Z0 if w0 else b[0]-1)
