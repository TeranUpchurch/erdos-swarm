"""Covering-mass computation for Erdos #9.
For an odd prime q with d = ord_q(2), H = <2> mod q, and residue n mod q,
S_q(n) = {(a,b) mod d : 2^a + 2^b = n mod q}.  mu_q = max_n |S_q(n)| / d^2.
A finite covering (n mod Q such that every (a,b) has some q | n-2^a-2^b)
using a prime set P requires sum_{q in P} mu_q >= 1 (union bound).
Print cumulative sum of mu_q over primes q <= Y (all primes, ignoring that
their orders must share a common lcm, so this is a generous upper bound)."""
import numpy as np, sys

def primes(N):
    s = np.ones(N + 1, bool); s[:2] = False
    for i in range(2, int(N**.5) + 1):
        if s[i]: s[i*i::i] = False
    return np.nonzero(s)[0]

Y = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
tot = 0.0
marks = [10, 30, 100, 300, 1000, 3000, 10000, 30000]
for q in primes(Y):
    q = int(q)
    if q == 2: continue
    H = []; x = 1
    while True:
        H.append(x); x = 2 * x % q
        if x == 1: break
    d = len(H)
    ind = np.zeros(q); ind[H] = 1
    f = np.fft.rfft(ind)
    r = np.rint(np.fft.irfft(f * f, q)).astype(int)
    mu = r.max() / d**2
    tot += mu
    if q < 60: print(q, d, r.max(), round(mu, 4), round(tot, 4))
    while marks and q >= marks[0]:
        print('Y=', marks.pop(0), 'cum mass', round(tot, 4));
print('final', Y, tot)
