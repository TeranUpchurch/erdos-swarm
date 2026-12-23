"""weak-order cell SAT, self-similar: order reversed (sg=-1) or kept under x->r x. args: r lo periods w fr(ints rel. to lo) sg anti D..."""
import sys
from weak import solve
from weak2 import strict
from gen import tuples
def main(r,lo,per,w,fr,sg,anti,Ds,show=True,label=''):
    b=[]; s=1
    for p in range(per):
        b+=[f*s for f in fr]; s*=r
    b.append(lo*s); M=lo*s; m=len(fr)
    t,n=tuples(M,b[0],b,b[0]-1 if w==0 else 1,w)
    nm=lambda c: '0' if c==0 else ('+' if c>0 else '-')+str(b[abs(c)-1])
    def ex(D):
        st=strict(n,D)
        def e(s,le,tw):
            st(s,le,tw)
            up=lambda i: i+m if i>0 else i-m if i<0 else 0
            for i in range(-n+m,n-m+1):
                for j in range(-n+m,n-m+1):
                    if i==j or 0 in(i,j): continue
                    a=le[i,j]; c=le[up(i),up(j)] if sg>0 else le[up(j),up(i)]
                    s.add_clause([-a,c]); s.add_clause([a,-c])
            if anti:
                for i in range(-n,n+1):
                    for j in range(-n,n+1):
                        if i!=j and (i,j)!=(-j,-i): s.add_clause([-le[i,j],le[-j,-i]])
        return e
    out=[]
    for D in Ds:
        out.append(solve(t,list(range(-n,n+1)),extra=ex(D),label=f'{label} r={r} fr={fr} per={per} w={w} sg={sg} anti={anti} D={D}',names=nm,show=show))
    return out
if __name__=='__main__':
    a=sys.argv
    main(int(a[1]),int(a[2]),int(a[3]),int(a[4]),list(map(int,a[5].split(','))),int(a[6]),int(a[7]),list(map(int,a[8:])))
