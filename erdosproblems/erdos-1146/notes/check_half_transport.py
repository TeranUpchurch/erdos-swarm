"""Exact half-turn flow and binary dual costs in units of 1/n."""
from itertools import product
from check_flat_support import lift,transport,Counter,maxima,smooth

def analyze(f,S):
    n=len(f)
    d=n//2
    labels=[d]+sorted(S-{0,d})
    H=[n*t-sum(f) for t in f]
    E,W=transport(f,labels,H)
    mass=sum(W[e] for e,s in E.items() if s==d)
    L={x for (x,y),s in E.items() if s==d}
    U={(x+d)%n for x in L}
    b=len(L)
    if not b:
        assert mass==0
        return 0,0,0
    assert b*(n-b)<=2*mass<=n*b
    # Collapse equal pairs by averaging then taking a threshold.
    free=[x for x in range(d) if x not in L|U]
    best=n*b
    for bits in product((0,1),repeat=len(free)):
        A=U|{y for x,t in zip(free,bits) if t for y in (x,x+d)}
        if all(x not in A or y in A for x,y in E):
            best=min(best,sum(H[x] for x in A))
    assert mass<=best
    return b,mass,best

def test(n,sets,roots=False):
    counts=Counter()
    for S in sets:
        _,opt=maxima(n,S)
        for f in opt:
            b,w,c=analyze(f,S)
            counts.update(dict(cases=1,mixed=int(b>0),below_cap=int(2*w<n*b),gap=int(c>w)))
            if c>w and counts['gap']==1:print('gap',n,S,f,b,w,c)
            if roots:
                for o in range(n):
                    p=lift(f,[n//2]+sorted(S-{0,n//2}),o,True)
                    counts['range'+str(max(p)-min(p))]+=1
    print(n,counts,flush=True)

if __name__=='__main__':
    for n in (4,8,16):test(n,[smooth(n)-{n}],True)
    test(8,({0,4}|{x for x in range(8) if mask>>x&1}
            for mask in range(256) if mask&170 and not mask&17))
