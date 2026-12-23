import sympy
# X^2 - 12 s^2 = -3, X = 2p+1  <=>  p^2+p+1 = 3 s^2
# fundamental unit of Q(sqrt12): 7+2sqrt12
X, s = 3, 1
ps = []
for i in range(40):
    if (X-1) % 2 == 0:
        p = (X-1)//2
        if p > 3 and sympy.isprime(p):
            assert p*p+p+1 == 3*s*s
            ps.append((p, s))
    X, s = 7*X + 24*s, 2*X + 7*s
print("primes p with p^2+p+1 = 3 s^2:", [p for p, _ in ps][:6])
for i in range(len(ps)-1):
    p, a = ps[i]; q, b = ps[i+1]
    x = p*q
    sig = (p*p+p+1)*(q*q+q+1)
    y = 3*a*b
    assert y*y == sig
    print("x=p*q, p=%d, ratio-1 = %.3e" % (p, sig/(x*x)-1))
    if i > 3: break
