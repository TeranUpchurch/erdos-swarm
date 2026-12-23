import numpy as np, math, sys
from fractions import Fraction
N = 2_000_000
sieve = np.ones(N+1, dtype=bool); sieve[:2] = False
for i in range(2, int(N**0.5)+1):
    if sieve[i]: sieve[i*i::i] = False
primes = np.nonzero(sieve)[0]

def floors(C, N):
    # exact floors for rational C via Fraction, else float (fine up to 2e6)
    out = []; k = 0
    while True:
        v = math.floor(C**k) if not isinstance(C, Fraction) else (C.numerator**k)//(C.denominator**k)
        if v > N: break
        out.append(v); k += 1
    return sorted(set(out))

def stats(C, N):
    A = floors(C, N)
    rep = np.zeros(N+1, dtype=bool)
    for a in A:
        p = primes[primes + a <= N]
        rep[p + a] = True
    res = []
    for X in (N//8, N//2, N):
        res.append(round(rep[:X+1].sum()/X, 4))
    lc = math.log(float(C))
    return res, round(1-math.exp(-1/lc), 4) if lc > 0 else None

for C in [Fraction(3,2), Fraction(5,3), 2**0.5, math.e, 2.0, 3.0, 1.1, 10.0, math.pi]:
    print(C, stats(C, N))
