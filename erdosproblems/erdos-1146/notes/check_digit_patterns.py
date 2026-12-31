"""Exact signed digits, empirical dimensions, and dyadic phase corrections."""
from fractions import Fraction as Q
from itertools import product

def centered(v):
    return v-(v+Q(1,2))//1

def dimension(rows,n):
    # A coordinate can be added only if each trace still splits.
    best=0
    def visit(classes,i,depth):
        nonlocal best
        best=max(best,depth)
        if min(map(len,classes))<=1:
            return
        for j in range(i,n):
            parts=[]
            for c in classes:
                b=[set(),set()]
                for w in c:
                    b[(w>>j)&1].add(w)
                if not min(map(len,b)):
                    break
                parts.extend(b)
            else:
                visit(parts,j+1,depth+1)
    visit([rows],0,0)
    return best

def test(p,q,a,H):
    N=4**H
    b={(i,j):centered(Q(a*q**j,p**i)) for i in range(H+1) for j in range(3*H)}
    c={(i,j):p*v-b[i-1,j] for (i,j),v in b.items() if i}
    assert all(v in (-1,0,1) and (not v or abs(b[t])>=Q(1,2*p)) for t,v in c.items())
    grid=list(product(range(1,H+1),range(H)))
    rows=set()
    checked=0
    for i,j in product(range(2*H+1),repeat=2):
        s=p**i*q**j
        if i<=H:
            for sign in (-1,1):
                rows.add(sum(1<<l for l,(x,y) in enumerate(grid) if c.get((x-i,y+j),0)==sign))
        if s>N:
            continue
        for x,y in grid:
            z=b[x,y]
            alpha=z-centered(N*z)/N
            assert alpha and (N*alpha).denominator==1
            val=sum(Q(c.get((x-i-u,y+j),0),p**(1+u)) for u in range(H))
            assert val==centered(s*z)
            assert centered(val-Q(s,N)*centered(N*z))==centered(s*alpha)
            checked+=1
    return checked,dimension(rows,H*H),len(rows)

if __name__=='__main__':
    for p,q in [(2,3),(3,2)]:
        for H in (2,3,4,5):
            out=[test(p,q,a,H) for a in range(1,min(p**H,20)) if a%p]
            print(p,H,sum(t[0] for t in out),min(t[1] for t in out),max(t[1] for t in out))
