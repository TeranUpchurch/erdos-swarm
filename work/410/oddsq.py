import sys, math
from math import isqrt
import numpy as np
N = int(sys.argv[1]) if len(sys.argv) > 1 else 10**7
spf = np.zeros(N+1, dtype=np.int64)
for i in range(2, isqrt(N)+1):
    if spf[i] == 0:
        s = spf[i*i::i]
        mask = s == 0
        s[mask] = i
        spf[i*i::i] = s
spf_l = spf.tolist()

def fac(x):
    f = {}
    while x > 1:
        p = spf_l[x] or x
        e = 0
        while x % p == 0:
            x //= p; e += 1
        f[p] = e
    return f

def sigma_f(f):
    s = 1
    for p, e in f.items():
        s *= (p**(e+1)-1)//(p-1)
    return s

def factor_big(n):
    # trial division then fallback (sympy)
    import sympy
    return sympy.factorint(n)

sols = []
for x in range(3, N+1, 2):
    f = fac(x)
    f2 = {p: 2*e for p, e in f.items()}
    s = sigma_f(f2)
    r = isqrt(s)
    if r*r == s:
        sols.append((x, r))
print("odd x<=N with sigma(x^2) square:", len(sols))
for x, y in sols:
    # chain continue
    chain = [x, y]
    cur = y
    for _ in range(5):
        fy = factor_big(cur)
        s = sigma_f({p: 2*e for p, e in fy.items()})
        r = isqrt(s)
        if r*r == s:
            chain.append(r); cur = r
        else:
            break
    print(x, y, "ratio %.4f" % (y*y/(x*x)), "chain len", len(chain)-1, chain if len(chain) > 2 else "")
