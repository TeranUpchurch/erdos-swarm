"""Enumerate all residue decision trees and all endpoint choices."""
from fractions import Fraction as Q
from check_interval_fold import smooth
from functools import cache
from itertools import product

def test(k,binary):
    n=1<<k
    S=({0}|{1<<i for i in range(k)}) if binary else smooth(n)-{n}
    @cache
    def expansion(m,b):
        T={s%m for s in S if s<(m<<b)}
        if len(T)==m:return None
        def cost(A):
            y=len({(x+s)%m for x in A for s in T})
            return Q(m*(y-len(A)),len(A)*(m-y)) if y<m else None
        best=None
        for mask in range(1,1<<m):
            z=cost([i for i in range(m) if mask>>i&1])
            if z is not None and (best is None or z<best):best=z
        return best
    counts=0
    adaptive=0
    for mask in range(1,1<<n,2 if k==3 else 514):
        X={x for x in range(n) if mask>>x&1}
        for j in (1,2):
            U=X
            for _ in range(j):U={(x+s)%n for x in U for s in S}
            fixed_cost={}
            def visit(r,a):
                A={x for x in X if x%(1<<a)==r}
                rows=[]
                for b in range(k-a):
                    m=1<<(k-a-b)
                    mu=expansion(m,b)
                    H={(x-r)>>a for x in A}
                    occ=[sum(i+m*l in H for l in range(1<<b)) for i in range(m)]
                    p=[Q(sum(v>=t for v in occ),m) for t in range(1,1+(1<<b))]
                    assert sum(z*(1-z) for z in p)/(1<<b)==Q(sum(abs(u-v) for u in occ for v in occ),2*m*m*(1<<b))
                    def F(z):
                        if mu is None:return int(z>0)
                        d=(1+mu)**j
                        return d*z/(1+(d-1)*z)
                    lower=m*sum(F(z) for z in p)
                    fixed_cost[a,b]=fixed_cost.get((a,b),0)+lower
                    V=A
                    for _ in range(j):V={(x+s)%n for x in V for s in S if s%(1<<a)==0}
                    assert V<=U and lower<=len(V)
                    rows.append((lower,len(V)))
                fixed=max(z[0] for z in rows)
                if a+1<k:
                    left,_=visit(r,a+1)
                    right,_=visit(r+(1<<a),a+1)
                    rows.extend((x+y,u+v) for (x,u),(y,v) in product(left,right))
                return rows,fixed
            rows,fixed=visit(0,0)
            for z,v in rows:assert z<=v<=len(U)
            counts+=len(rows)
            adaptive+=max(z for z,v in rows)>max(fixed_cost.values())
    print(n,binary,counts,adaptive)
if __name__=='__main__':
    for binary in (False,True):
        for k in (3,4):test(k,binary)
