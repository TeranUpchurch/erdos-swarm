"""Find the exact doubled expansion by enumerating projected boundary subsets."""
from check_lift_blocks import Q,smooth,cheeger,coherent

def lift(n,S):
    E=[(x,(x+s)%n,(x+s)//n%2) for x in range(n) for s in S]
    parent=cheeger(n,{s%n for s in S})
    best=parent
    trials=0
    for mask in range(1,1<<n):
        P={i for i in range(n) if mask>>i&1}
        p=len(P)
        if 2*p<=n:continue
        D={y for x,y,c in E if x in P}-P
        e=len(D)
        for bits in range(1,1<<e):
            B={i for j,i in enumerate(sorted(D)) if bits>>j&1}
            A={x for x,y,c in E if x in P and y in B}
            a,b=len(A),len(B)
            if 2*(p-a)>=n or not coherent(n,E,A,B):continue
            trials+=1
            ratio=Q(2*e+a-b,n-abs(2*p-a-n))
            if ratio<parent:
                slack=e-parent*(n-p)
                assert b-a>2*slack-parent*(2*p-n)+parent*abs(a-(2*p-n))
                assert parent*a>slack
            best=min(best,ratio)
    direct=cheeger(2*n,S)
    assert best==direct,(S,best,direct)
    return trials

if __name__=='__main__':
    for n in (2,4,8):
        print(n,[lift(n,S) for S in (smooth(2*n)-{2*n},{0}|{1<<i for i in range(n.bit_length())})])
    print('other label sets',sum(lift(4,{0,1,4}|{v for i,v in enumerate([2,3,5,6,7]) if m>>i&1}) for m in range(32)))
