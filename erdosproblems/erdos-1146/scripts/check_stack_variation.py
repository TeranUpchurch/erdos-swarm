"""Integer checks on starts, rank oscillations and squared deviations."""
from random import Random

def test(n,X):
    S={0}|{2**i*3**j for i in range(n.bit_length()) for j in range(n.bit_length()) if 2**i*3**j<n}
    gain=len({(x+s)%n for s in S for x in X})-len(X)
    checks=0
    for m in sorted(t for t in S if t%2):
        for b in range(n.bit_length()):
            R=2**b
            for e in range(1,n.bit_length()):
                L=2**e
                if m*L*R>n:break
                p=[sum((w+j*m*L)%n in X for j in range(R)) for w in range(n)]
                rows=[[sum(p[(w+i*m)%n]>=t for i in range(L)) for t in range(1,R+1)] for w in range(n)]
                assert sum(max(a)-min(a) for a in zip(*rows))<=gain
                means=[sum(col) for col in zip(*rows)]
                if b:
                    d=R//2
                    prev=[sum(sum((w+j*m*L)%n in X for j in range(d))>=t
                              for w in range(n))*L for t in range(1,d+1)]
                    diff=[u-prev[i//2] for i,u in enumerate(means)]
                    loss=sum((w+m*L*d)%n not in X for w in X)
                    assert sum(diff)==0
                    assert sum(map(abs,diff))<=R*L*loss
                    assert 2*sum(z*z for z in diff)<=(R*L*loss)**2
                for row in rows:
                    z=[abs(u*n-L*len(X)) for u in row]
                    cap=(n+2*b*R*L)*gain
                    assert sum(z)<=cap and sum(u*u for u in z)<=cap*cap
                    assert sum(u*u for u in z)<=((n-R*L+4*R*L)*gain)**2
                    if n==R*L and len(X)==n-1:
                        assert sum(u*u for u in z)==R*(R-1)*L*L
                    checks+=1
    return checks

if __name__=='__main__':
    r=Random(1146)
    print(sum(test(n,{i for i in range(n) if v>>i&1}) for n in (4,8,16,32,64)
              for v in (range(1<<n) if n<=8 else [r.getrandbits(n) for _ in range(12)])))
