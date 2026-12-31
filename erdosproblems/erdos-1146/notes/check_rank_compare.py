"""Exact tests for submodular probes of optimal cyclic expansion pairs."""
from itertools import combinations
from fractions import Fraction as Q
from check_interval_fold import smooth

def rank(bits,vectors):
    span={0}
    r=0
    for i,v in enumerate(vectors):
        if bits>>i&1 and v not in span:
            span|={z^v for z in span}
            r+=1
    return r

def test(n,S):
    mask=(1<<n)-1
    labels=sorted(S-{0})
    def rot(a,r):return ((a<<r)|(a>>(n-r)))&mask
    D=[0]*(mask+1)
    best=None
    pairs=[]
    for a in range(1,mask):
        t=a&-a
        if a==t:
            for r in S:D[a]|=rot(a,r)
        else:D[a]=D[t]|D[a-t]
        b=D[a]
        if b==mask:continue
        mu=Q(n*(b.bit_count()-a.bit_count()),a.bit_count()*(n-b.bit_count()))
        if best is None or mu<best:best,pairs=mu,[]
        if mu==best:pairs.append((a,b))
    if not pairs:return
    m=len(labels)
    weights=[[1+(i%7) for i in range(m)],[1<<(i%3) for i in range(m)]]
    probes=[[rank(z,w) for z in range(1<<m)] for w in weights]
    probes+=[[min(j,z.bit_count()) for z in range(1<<m)] for j in range(1,m+1)]
    count=0
    for a,b in pairs:
        x,y=Q(a.bit_count(),n),Q(b.bit_count(),n)
        R,P=1+best*(1-y),1+best*x
        def rows(A):
            return [sum(((A>>((i-r)%n))&1)<<j for j,r in enumerate(labels)) for i in range(n) if not A>>i&1]
        U,V=rows(a),rows(b)
        for F in probes:
            for order in (range(m),reversed(range(m))):
                z=0
                bound=Q()
                for i in order:
                    w=z|1<<i
                    for j in range(1,F[1<<i]+1):
                        du=Q(sum(F[t&w]-F[t&z]>=j for t in U),n)
                        dv=Q(sum(F[t&w]-F[t&z]>=j for t in V),n)
                        assert P*dv-R*du<=best*du*dv
                        bound+=du*dv
                    z=w
                u,v=Q(sum(F[t] for t in U),n),Q(sum(F[t] for t in V),n)
                assert P*v-R*u<=best*bound<=best*(y-x)*v
                count+=1
    print(n,len(S),len(pairs),count,flush=True)

if __name__=='__main__':
    for k in (2,3,4):
        n=1<<k
        for S in (smooth(n)-{n},{0}|{1<<i for i in range(k)}):test(n,S)
