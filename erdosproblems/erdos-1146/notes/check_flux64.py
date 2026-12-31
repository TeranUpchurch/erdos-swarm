"""Exact order-64 extremizers and joint flow. Desktop Codex 2026-12-31."""
from check_flux32 import smooth, budgets
from itertools import combinations
n=64
G=set(range(n))
S=smooth(n)-{n}
D=G-{(i+j)%n for i in S for j in S}
assert {(i+j+k)%n for i in S for j in S for k in S} == G

def span_three():
    for b in range(1,len(D)+1):
        for Y in combinations(sorted(D),b):
            possible = set.intersection(*({(y-d)%n for d in D} for y in Y))
            for a in range(b,len(possible)+1):
                for tail in combinations(sorted(possible-{0}),a-1):
                    X={0,*tail}
                    L={(x+s)%n for x in X for s in S}
                    H={(y-s)%n for y in Y for s in S}
                    assert not L&H
                    F=G-L-H
                    t=max(0,min(len(F),32+a-b-len(H)))
                    score=1024+128*(a+b)-(len(H)+t+b-a-32)**2
                    yield score,X,set(Y),H,F,t
def span_two():
    # Every contender has at least 13 maxima after reflection.
    full=(1<<n)-1
    masks=[full ^ sum(1<<((x+s)%n) for s in S) for x in range(n)]
    seen={masks[0]}
    for mask in masks[1:]:
        seen.update({Y&mask for Y in seen if (Y&mask).bit_count()>=13})
    for Y in seen:
        X={x for x,mask in enumerate(masks) if Y&mask==Y}
        a=min(len(X),Y.bit_count())
        b=min(Y.bit_count(),a+32)
        score=n*(a+b)-(a-b)**2
        if score>=1543:
            yield score,X,{i for i in G if Y>>i&1},a,b
def winner():
    data=list(span_three())
    best=max(v[0] for v in data)
    assert best==1543
    leaders=set()
    for score,X,Y,H,F,t in data:
        if score!=best:
            continue
        assert t==len(F)
        f=tuple(0 if i in X else 3 if i in Y else 2 if i in H|F else 1 for i in range(n))
        assert all(f[(x+s)%n]<=f[x]+1 for s in S for x in G)
        assert n*sum(a*a for a in f)-sum(f)**2==best
        leaders.add(f)
    assert len(leaders)==4
    f=min(leaders)
    assert leaders <= {f[i:]+f[:i] for i in G}
    return f
def certificate(f,cap=False):
    from math import gcd
    W=budgets(f)
    E=[(x,(x+s)%n,((s&-s).bit_length()-1,f[x])) for x in G for s in sorted(S)
       if f[(x+s)%n]==f[x]+1]
    rows=[[int(y==i)-int(x==i) for x,y,k in E]+[n*f[i]-sum(f)] for i in range(n)]
    rows+=[[int(k==key) for x,y,k in E]+[W[key]] for key in sorted(set(W)|{k for x,y,k in E})]
    capped=[i for i,(x,y,k) in enumerate(E) if cap and W[k]>32]
    rows=[r[:-1]+[0]*len(capped)+r[-1:] for r in rows]
    p=len(E)+len(capped)
    for j,i in enumerate(capped):
        r=[0]*p+[32]
        r[i]=r[len(E)+j]=1
        rows.append(r)
    m=len(rows)
    tab=[[v*(1 if row[-1]>=0 else -1) for v in row[:-1]]+
         [int(i==j) for j in range(m)]+[abs(row[-1])] for i,row in enumerate(rows)]
    obj=[sum(c)-int(p<=j<p+m) for j,c in enumerate(zip(*tab))]
    basis=list(range(p,p+m))
    def eliminate(r):
        if not r[col]:
            return r
        v=[a*pivot[col]-b*r[col] for a,b in zip(r,pivot)]
        g=gcd(*v)
        return [a//g for a in v] if g>1 else v
    for _ in range(10000):
        col=next((i for i,a in enumerate(obj[:-1]) if a>0),None)
        if col is None:
            break
        h=None
        for i,r in enumerate(tab):
            if r[col]<=0:
                continue
            if h is None or (r[-1]*tab[h][col],basis[i]) < (tab[h][-1]*r[col],basis[h]):
                h=i
        assert h is not None
        pivot=tab[h]
        tab=[eliminate(r) if i!=h else r for i,r in enumerate(tab)]
        obj=eliminate(obj)
        basis[h]=col
    else:
        raise AssertionError('pivot limit')
    from fractions import Fraction
    sol={j:Fraction(r[-1],r[j]) for r,j in zip(tab,basis)}
    if obj[-1]:
        print('infeasible',obj[-1],obj[p:p+m])
        return False
    assert min(sol.values())>=0
    assert all(sum(a*sol.get(i,0) for i,a in enumerate(row[:-1]))==row[-1] for row in rows)
    print('verified',len(E),sum(sol.get(j,0)>0 for j in range(len(E))))
    return True

if __name__=='__main__':
    assert not list(span_two())
    f=winner()
    assert certificate(f)
    assert certificate(f,cap=True)
    print('maximum variance 1543/4096')
