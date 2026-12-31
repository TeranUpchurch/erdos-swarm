"""Check exact projected errors, variance decomposition and Fourier window factors."""
from check_profile_fold import ball
from cmath import exp,pi
from fractions import Fraction as Q
from math import sin

def test(k,p,a):
    N=2**k
    P=p**a
    f=[next(i for i in range(k+1) if x in ball(N,i)) for x in range(N)]
    freq=[abs(sum(f[x]*exp(-2j*pi*x*b/N) for x in range(N))/N)**2 for b in range(N)]
    lhs=Q()
    tests=0
    for w in range(N):
        g=[f[(w+i)%N] for i in range(P)]
        err=[1+abs(g[i]-f[(w+i+P)%N]) for i in range(P)]
        variance=Q(sum(t*t for t in g),P)-Q(sum(g),P)**2
        lhs+=variance/N
        def avg(h,r):
            return [Q(sum(h[i::r]),P//r) for i in range(r)]
        increments=[]
        for l in range(a):
            r=p**l
            h=avg(g,r)
            for d in range(1,a-l+1):
                L=r*p**d
                v,e=avg(g,L),avg(err,L)
                for s in ball(N,1):
                    if s<=p**d*2**(a-l-d):
                        for i in range(L):
                            assert v[i]-v[(i-r*s)%L]<=e[i]
                            tests+=1
                if d==1:
                    increments.append(sum((v[i]-h[i%r])**2 for i in range(L))/L)
        assert sum(increments)==variance
    def kernel(t):
        return sum(exp(2j*pi*t*i) for i in range(P))/P
    rhs=sum(freq[b]*(1-abs(kernel(b/N))**2) for b in range(1,N))
    assert abs(float(lhs)-rhs)<1e-8
    if p==2 and a>=5:
        for d in range(1,a-3):
            for b in range(N):
                t=min(b,N-b)/N
                if 1/P<=t<=2**d/P:
                    j=round(P*t)
                    assert abs(kernel(t-j/P))>=2/pi-1e-9
                    assert sin(pi*j/P)/(pi*j/P)>=2/pi
                    assert 1-j/2**(d+2)>=.75
    return tests

if __name__=="__main__":
    print([test(6,*case) for case in [(2,5),(2,6),(3,2),(3,3)]])
