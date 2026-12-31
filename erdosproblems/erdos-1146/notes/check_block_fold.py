"""Exact tests of two distinct offsets on every binary digit block."""
from fractions import Fraction as Q
from functools import cache
from collections import Counter
from check_interval_fold import independent, allowed

@cache
def setup(k,a,b,m):
    L=2**(b-a)
    s=allowed(2**(k-a),m)
    edges={(x,(h-x-1)%L) for h in s for x in range(L)}
    adj=[sum(1<<j for i,j in edges if i==x) for x in range(L)]
    def alpha(mask):
        best=0
        while mask:
            v=mask&-mask
            mask^=v
            best=max(best,1+alpha(mask&~adj[v.bit_length()-1]))
        return best
    best=alpha(sum(1<<i for i in range(L) if not adj[i]>>i&1))
    return edges,Q(L-2*best,L)

def run(k,m):
    n=2**k
    stats=Counter()
    for A in independent(n,m):
        size=A.bit_count()
        D=Q(n-2*size,n)
        p=[[sum(A>>x&1 for x in range(i,n,1<<j))*(1<<j)-size for i in range(1<<j)]
           for j in range(k+1)]
        v=[Q(sum(x*x for x in row),len(row)*n*n) for row in p]
        assert v[-1]==(1-D**2)/4
        for b in range(1,k+1):
            assert 0<=v[b]-v[b-1]<=D/2
            P=1<<b
            for a in range(b):
                M=1<<a
                L=P//M
                edges,opt=setup(k,a,b,m)
                W=v[b]-v[a]
                prob=[]
                C=[]
                for x in range(L):
                    def corr(j):
                        row=p[j]
                        return Q(sum(t*row[(M*(2*x+1)-1-i)%len(row)]
                                     for i,t in enumerate(row)),len(row)*n*n)
                    c=corr(b)-corr(a)
                    C.append(c)
                    hits=[p[b][(M*x+z)%P]+p[b][(M*(x+1)-1-z)%P]+2*size-n for z in range(P)]
                    H=Q(sum(map(abs,hits)),P*n)
                    assert H>=D and H>=2*(W+c)
                    prob.append(D/H)
                assert sum(prob)/L>=opt
                avg=sum(C)/L
                assert abs(avg)<=D/2
                assert sum((c-avg)**2 for c in C)/L<=D*W/2
                for x,y in edges:
                    for z in range(P):
                        assert p[b][(M*x+z)%P]+p[b][(M*(y+1)-1-z)%P]<=n-2*size
                stats["blocks"]+=1
                stats["cross"]+=len(edges)*P
                stats["interior"]+=int(0<a<b<k and W>0)
    return stats

if __name__=="__main__":
    print(sum((run(k,m) for k in (3,4,5) for m in (1,2)),Counter()))
