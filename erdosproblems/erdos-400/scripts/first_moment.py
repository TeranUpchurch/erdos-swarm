# First-moment heuristic for Erdos 400 (k summands): log_X of the expected number of
# k-tuples (sum fixed) meeting the digit-sum conditions at 2,3,5,7,... when the excess is (k-1)log2 X.
import numpy as np, math
def trans(p,k):
    dist=np.zeros(k*(p-1)+1); dist[0]=1
    for _ in range(k):
        nd=np.zeros(len(dist)+p-1)
        for d in range(p): nd[d:d+len(dist)]+=dist/p
        dist=nd[:k*(p-1)+1]
    P=np.zeros((k,k))
    for c in range(k):
        for s,pr in enumerate(dist): P[c,(s+c)//p]+=pr
    return P
def upper_rate(p,k,r):
    P=trans(p,k); cs=np.arange(k)
    Lam=lambda t: math.log(max(abs(np.linalg.eigvals(P*np.exp(t*cs)[None,:]))))
    f=lambda t:t*r-Lam(t)
    lo,hi=0.0,30.0          # one-sided: only t>=0 (need at least r carries per digit)
    for _ in range(300):
        a=lo+(hi-lo)/3;b=hi-(hi-lo)/3
        if f(a)<f(b): lo=a
        else: hi=b
    return max(0.0,f((lo+hi)/2))
def slack(k,c=None):
    c=(k-1)/math.log(2) if c is None else c
    binary=(k-1)-0.5*math.log2(k) if abs(c-(k-1)/math.log(2))<1e-12 else None
    odd=sum(upper_rate(p,k,c*math.log(p)/(p-1))/math.log(p) for p in (3,5,7,11,13,17,19,23))
    return binary,odd,(k-1)-binary-odd
for k in range(2,15):
    b,o,s=slack(k)
    print(f"k={k:2d}  binary cost {b:.4f}  odd-prime cost {o:.4f}  slack {s:+.4f}")
