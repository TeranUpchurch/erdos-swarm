"""Test joint compression of the directed distance and integer heights."""
from check_tight_flow import maxima,smooth

def sort(f):
    if len(f)==1:return list(f)
    d=len(f)//2
    pairs=list(zip(f[:d],f[d:]))
    return sort([min(z) for z in pairs])+sort([max(z) for z in pairs])

def distance(n,S):
    a=[n]*n
    a[0]=0
    q=[0]
    for x in q:
        for s in S:
            y=(x+s)%n
            if a[y]==n:
                a[y]=a[x]+1
                q.append(y)
    assert len(q)==n
    return a

def test(n,S,exhaust):
    D=distance(n,S)
    C=sort(D)
    assert sorted(D)==sorted(C)
    L=(len(S)-1).bit_length()
    witness=[(x.bit_count()+L-1)//L for x in range(n)]
    assert all(w<=c for w,c in zip(witness,C))
    examples=[D,witness]
    if exhaust:examples.extend(maxima(n,S)[1])
    for f in examples:
        F=sort(f)
        assert sorted(F)==sorted(f)
        if f!=witness:
            assert all(f[(x+s)%n]<=f[x]+1 for x in range(n) for s in S)
        for x in range(n):
            assert all(F[y]-F[x]<=C[y&~x] for y in range(n))
            assert all(C[x|y]<=C[x]+C[y] for y in range(n))
    return len(examples)*n*n

if __name__=='__main__':
    count=0
    for k in range(1,10):
        n=1<<k
        for S in (smooth(n)-{n},{0}|{1<<i for i in range(k)}):
            count+=test(n,S,k<=4)
    print(count,'ordered comparisons')
    for k in range(4,31):
        if (1<<k)>10**6:break
        n=1<<k
        S=smooth(n)-{n}
        L=(len(S)-1).bit_length()
        violation=next((s for s in sorted(S) if s.bit_count()>L),None)
        if violation:
            print('original violation',k,L,violation,violation.bit_count())
            break
