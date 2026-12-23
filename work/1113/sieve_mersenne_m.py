import sympy, sys
# For m = 2^e - 1, sieve k in [1,K] by odd primes < B and list survivors.
K = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
B = 100000
for e in [33, 97, 125, 129, 145, 153, 177, 193]:
    m = 2**e - 1
    alive = [True]*(K+1)
    for p in sympy.primerange(3, B):
        if m % p == 0:
            continue
        t = (-pow(m, -1, p)) % p
        d = sympy.n_order(2, p)
        x = 1
        for k0 in range(d):
            if x == t:
                for k in range(k0, K+1, d):
                    alive[k] = False
                break
            x = x*2 % p
    s = [k for k in range(1, K+1) if alive[k]]
    print(e, len(s), s[:40], flush=True)
