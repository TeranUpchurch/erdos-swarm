"""Exhaust binary heights up to translation and test local ratio."""
from check_translate_sort import smooth,choices,Q

def scan(n,S,verify=False):
    mask=(1<<n)-1
    def rot(a,r):return ((a>>r)|(a<<(n-r)))&mask
    expand=[0]*(1<<n)
    for a in range(1,mask+1):
        u=a&-a
        if u==a:
            for s in S:expand[a]|=rot(a,s)
        else:expand[a]=expand[a-u]|expand[u]
    def gap(a):return expand[a].bit_count()-a.bit_count()
    def phi(a):
        b=gap(a)
        return b*(3*n-b)
    count=0
    best=Q(1000000)
    avgmin=None
    for a in range(1,mask):
        copies=[rot(a,r) for r in range(1,n//2+1)]
        if any(min(z,rot(a,n-i))<a for i,z in enumerate(copies,1)):continue
        count+=1
        p=phi(a)
        scores=[(2*p-phi(a&z)-phi(a|z),2*(a&~z).bit_count()**2) for z in copies if z!=a]
        q=max(Q(c,d) for c,d in scores)
        if verify:
            g=tuple((a>>i)&1 for i in range(n))
            assert max(choices(g,S))[0]==q
        best=min(q,best)
        full=Q(phi(a),a.bit_count()*(n-a.bit_count()))
        ratio=q/full
        if avgmin is None or ratio<avgmin[0]:avgmin=ratio,a,q,full
    print(n,len(S),count,'minimum',best,'least local/full',avgmin,flush=True)

if __name__=='__main__':
    for k in (2,3,4):
        n=1<<k
        for S in (smooth(n)-{n},{0}|{1<<i for i in range(k)}):scan(n,S,k<=3)
