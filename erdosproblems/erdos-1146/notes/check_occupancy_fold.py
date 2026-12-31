"""Test stopping probabilities, Fourier-free martingale identities and both bounds."""
from collections import Counter
from fractions import Fraction as F
from check_profile_fold import ball

def test(n,m):
    S=ball(n,m)
    masks=[sum(1<<((s-x-1)%n) for s in S) for x in range(n)]
    stats=Counter()
    levels=[]
    L=2
    while L<n:
        edges={(i,(s-i-1)%L) for i in range(L) for s in S}
        best=max(a.bit_count() for a in range(1<<L)
                 if all(not(a>>x&1 and a>>y&1) for x,y in edges))
        levels.append((L,edges,F(L-2*best,L)))
        L*=2
    def check(A):
        a=len(A)
        D=F(n-2*a,n)
        full=[n*int(x in A)-a for x in range(n)]
        C=[sum(full[(x+z)%n]*full[(x-z)%n] for z in range(n)) for x in range(n)]
        assert sum(t*t for t in C)<=2*D*D*F(a*(n-a),n*n)*n**7
        for L,edges,opt in levels:
            q=n//L
            p=Counter(x%L for x in A)
            W=F(0)
            B=F(0)
            for x in range(L):
                c=sum((L*p[(x+z)%L]-a)*(L*p[(x-z)%L]-a) for z in range(L))
                assert sum(C[x%(L//2)::L//2])==c*q*(2*q)
                hits=[p[(x+z)%L]+p[(x-z)%L]-q for z in range(L)]
                h=sum(map(abs,hits))
                assert h>=n-2*a
                prob=F(sum(max(0,d) for d in hits),h)
                assert 1-2*prob==F(n-2*a,h)
                B+=(1-2*prob)/L
                W+=2*min(p[x],q-p[x])*(1-2*prob)/n
                if prob:
                    stats["positive"]+=1
            assert opt<=min(B,D+W)
            for x,y in edges:
                for z in range(L):
                    lo,hi=q-p[(x-z)%L],p[(x+z)%L]
                    if hi>lo:
                        assert p[(y+z)%L]<=lo and q-p[(y-z)%L]>=hi
                        stats["forced"]+=1
            stats["orders"]+=1
    def visit(A,rest):
        check(A)
        while rest:
            v=rest&-rest
            rest^=v
            i=v.bit_length()-1
            visit(A+[i],rest&~masks[i])
    visit([],sum(1<<i for i in range(n) if not masks[i]>>i&1))
    return stats

if __name__=="__main__":
    print(sum((test(n,m) for n in (8,16,32) for m in (1,2)),Counter()))
