import sys
from sympy import primerange
# For 2k<=n<=k^2 an exception needs: no carry adding k and n-k in base p, for all primes p<=k.
# Count survivors of (a) only primes in (k/2,k] (last-digit test), (b) all primes <= k (full Kummer).
def nocarry(n,k,p):
    m=n-k; c=0
    a,b=k,m
    while a or b:
        if a%p + b%p + c >= p: return False
        a//=p; b//=p
    return True
K=int(sys.argv[1]) if len(sys.argv)>1 else 120
for k in range(4,K+1):
    big=[p for p in primerange(k//2+1,k+1)]
    small=list(primerange(2,k//2+1))
    s1=0; s2=0; ex=[]
    for n in range(2*k,k*k+1):
        if all(n%p>=k-p for p in big):
            s1+=1
            if all(nocarry(n,k,p) for p in big+small if p<=k):
                s2+=1; ex.append(n)
    print(k,len(big),s1,s2,ex)
