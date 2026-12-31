"""Finite row sums for ray-escape.md. Desktop Codex, 2026-12-31."""
from math import log2, sin, pi


def check(k, L):
    rows = int(k/log2(3))+1
    # Truncate below 2^-16. Total omitted w per row is < 2e-8.
    energy = {i: 0. for i in range(L, 2*L+1)}
    triple = energy.copy()
    peak = 0.
    for j in range(rows):
        t = k-j*log2(3)
        I = int(t)
        z = 2**(I-t)
        e = b = 0.
        for r in range(-16, 2*L+1):
            v = z*2**r
            term = 4*sin(pi*v)**2
            e += term
            b += 4*sin(3*pi*v)**2
            if r >= L and I >= r+16:
                energy[r] += e
                triple[r] += b
            if r >= L:
                peak += term
        # Fill partial last rows omitted above.
        for u in range(L, 2*L+1):
            if I < u+16:
                for r in range(u-I, u+1):
                    v = z*2**r
                    energy[u] += 4*sin(pi*v)**2
                    triple[u] += 4*sin(3*pi*v)**2
    peak /= rows*(L+1)
    D = sum(triple[i]/energy[i] for i in energy)/(L+1)
    print(k, L, "top-row average", peak, "D(3)", D)
    assert peak > 1 and abs(D-1) < .2


def odd_test(k):
    from random import Random
    rng = Random(k)
    L = int(k**.5)
    rows = int(k/log2(3))+1
    for _ in range(3):
        a = rng.randrange(2**L+1, 2**(L+1), 2)
        total = third = 0.
        for j in range(rows):
            I = k-(3**j).bit_length()+1
            den = 1 << (k-I)
            v = (3**j)*a
            for h in range(min(I, L+18)+1):
                phase = (v % den)/den
                total += 4*sin(pi*phase)**2
                third += 4*sin(3*pi*phase)**2
                den *= 2
        print("odd", k, "mean per active site", total/(rows*L), "D(3)", third/total)
        assert 1.5 < total/(rows*L) < 2.5 and abs(third/total-1) < .2


if __name__ == "__main__":
    odd_test(1600)
    for width in (4, 8):
        check(50000, width)
