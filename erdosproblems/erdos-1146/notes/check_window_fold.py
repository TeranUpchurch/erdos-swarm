"""Local Fourier cancellation on arbitrary integer windows, with exact decision costs."""
from cmath import exp,pi
from fractions import Fraction as F
from check_interval_fold import independent, allowed

def check(n,A):
    p=[A>>x&1 for x in range(n)]
    d=n-2*sum(p)
    freq=[sum(p[x]*exp(-2j*pi*a*x/n) for x in range(n))/n for a in range(n)]
    H=[sum(abs(p[(x+z)%n]+p[(x-z)%n]-1) for z in range(n)) for x in range(n)]
    assert min(H)>=d
    cases=0
    maxratio=0.
    for L in range(2,n+1):
        high=[a for a in range(n) if min(a,n-a)*L>=n]
        v=sum(abs(freq[a])**2 for a in high)
        if v<1.e-10:
            continue
        C=[sum(freq[a]**2*exp(4j*pi*a*x/n) for a in high) for x in range(n)]
        assert all(H[x]/n>=2*v+2*C[x].real-1.e-8 for x in range(n))
        B=sum(abs(z)**2 for z in C[:L])/L
        T=sum((2*L-abs(i))*abs(C[i%n])**2 for i in range(1-2*L,2*L))/(2*L)**2
        assert B<=4*T+1.e-9
        # Each doubled arc has at most two preimages with squared mass <=2D each.
        for a in high:
            assert sum(abs(freq[b])**2 for b in high
                       if (2*(b-a)%n)*16*L<=n)<=4*d/n+1.e-9
        cost=sum(F(d,h) for h in H[:L])/L
        maxratio=max(maxratio,float(cost)*v*n/d)
        # Two shells per radius, sum of kernel bounds <= 1+16*pi^2/6.
        assert B<=4*8*(1+16*pi*pi/6)*d/n*v+1.e-8
        cases+=1
    return cases,maxratio

if __name__=='__main__':
    for n in (8,16,32):
        vals=[check(n,A) for A in independent(n,1)]
        print(n,len(vals),sum(t[0] for t in vals),max(t[1] for t in vals))
