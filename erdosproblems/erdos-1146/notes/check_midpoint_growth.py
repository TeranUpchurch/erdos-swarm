"""Exact midpoint enlargement and expansion cost on cyclic groups."""
from fractions import Fraction as Q
from check_interval_fold import smooth

def grow(S,t,n):
    return S|{(x+t)%n for x in S if (x+2*t)%n in S}

def test(n,S):
    mask=(1<<n)-1
    def shift(A,t):return ((A<<t)|(A>>(n-t)))&mask
    def sums(T):
        B=[0]*(mask+1)
        for s in T:B[1]|=1<<s
        for x in range(2,mask+1):
            z=x&-x
            B[x]=B[x-z]|shift(B[1],z.bit_length()-1)
        return B
    def inverse(B):
        return max(Q(x.bit_count()*(n-x.bit_count()),n*(B[x].bit_count()-x.bit_count())) for x in range(1,mask))
    B=sums(S)
    v=inverse(B)
    count=extra=0
    for t in sorted(S-{0}):
        T=grow(S,t,n)
        if S==T:continue
        extra+=len(T-S)
        D=sums(T)
        assert v**2-inverse(D)**2<=Q(1,2)
        for x in range(1,mask):
            y=B[x]
            u=shift(x,t)
            w=shift(y,t)
            assert (D[x|u]|(y|w))==y|w
            assert (D[x&u]|(y&w))==y&w
            assert (u&~x).bit_count()<=(y&~x).bit_count()
            count+=1
    print(n,len(S),count,extra,flush=True)

if __name__=='__main__':
    for k in (2,3,4):
        n=1<<k
        for S in (smooth(n)-{n},{0}|{1<<i for i in range(k)}):test(n,S)
