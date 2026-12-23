import numpy as np, math, sys
# For k, alpha: count k-smooth numbers in windows (n, n+k] for all n near k^alpha.
def lpf_smooth_flags(N, k):
    # flag[m]=1 if m is k-smooth, for m<=N
    rem = np.arange(N+1, dtype=np.int64)
    ps = [p for p in range(2, k+1) if all(p % q for q in range(2, int(p**0.5)+1))]
    for p in ps:
        pk = p
        while pk <= N:
            rem[pk::pk] //= p
            pk *= p
    return rem == 1
def rho(u):
    # Dickman rho via numeric integration
    h = 1e-4; n = int(u/h)+1
    r = np.ones(n+1)
    for i in range(int(1/h)+1, n+1):
        x = i*h
        j = i - int(1/h)
        r[i] = r[i-1] - h*r[j-1]/x
    return r[min(n, int(u/h))]
k = int(sys.argv[1]); a = float(sys.argv[2])
lo = int(k**(a-0.05)); hi = int(k**(a+0.05))
fl = lpf_smooth_flags(hi+k+1, k).astype(np.int64)
c = np.cumsum(fl)
w = c[lo+k:hi+k] - c[lo:hi]  # counts in (n, n+k]
print("k",k,"alpha",a,"rho",rho(a),"mean",w.mean()/k,"min",w.min()/k,"max",w.max()/k,"argmin",lo+w.argmin(),"argmax",lo+w.argmax())
