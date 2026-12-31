"""Finite checks of cross-classes.md. Parameters exercise identities, not rates."""
from fractions import Fraction


def weight(x):
    total = 0
    while x:
        x, digit = divmod(x, 3)
        total += digit
    return total


def check(k, d, u, r):
    n, q, p = 2**k, 3**(k//2), 3**u
    h = 2**(d+2*p)*p
    assert h < n
    shifts = {(a, 2**a*3**b) for a in range(k+1) for b in range(k+1)
              if 2**a*3**b <= n}
    t = {0} | {s for a, s in shifts if a < d}
    full = {0} | {s for _, s in shifts}
    w = [weight(z) for z in range(q)]
    assert all(w[(z+s) % q] <= w[z]+2**d for z in range(q) for s in t)
    level = sorted(w)[(q-1)//(10*r)]
    a0 = {z for z in range(q) if w[z] <= level}
    tower = [a0]
    for j in range(1, r):
        tower.append(tower[-1] | {(z-j*n) % q for z in a0})
    ratio, j = min((Fraction(len(tower[j+1]), len(tower[j])), j)
                   for j in range(r-1))
    assert ratio**(r-1) <= r
    v = tower[j]
    assert v | {(z-n) % q for z in v} == tower[j+1]
    base = v.copy()
    while len(base)*5 < q:
        for offset in range(q):
            extra = {(z+offset) % q for z in v} - base
            if len(extra)*q >= len(v)*(q-len(base)):
                base.update(extra)
                break
        else:
            raise AssertionError
    assert len(base)*2 <= q
    lifted = {x for x in range(n) if x % q in base}
    enlarged = {(x+s) % n for x in lifted for s in t}
    cover = {(z+s+c) % q for z in base for s in t for c in (0, -n)}
    assert all(x % q in cover for x in enlarged)
    for i in range(3, d+1):
        mod = 2**i
        selected = {x for x in range(n) if not x & (1 << (i-3))}
        seeds = {x for x in selected if x < h or x % p == 0}
        x0 = lifted & selected
        y0 = {(x+s) % n for x in x0 for s in full}
        assert y0 - selected <= enlarged
        aux = {(x+s) % n for x in seeds for s in full}
        assert selected <= aux
        residues = {(s+c) % p for a,s in shifts if a < i for c in (0,-n)}
        assert len(residues) <= 2*i*(u+1)
        assert all(y % p in residues or any((y-s) % n < h for s in t)
                   for y in aux-selected)
        for c in range(mod):
            group = range(c,n,mod)
            assert abs(len(lifted.intersection(group))*q-len(base)*len(group)) <= q*q
            if c not in selected:
                assert len(y0.intersection(group)) >= len(x0.intersection(
                    range((c-2**(i-3)) % mod,n,mod)))
        print(k, i, len(x0 | seeds), len(y0 | aux))


if __name__ == "__main__":
    for args in [(13, 3, 1, 4), (15, 4, 1, 5), (16, 5, 1, 6)]:
        check(*args)
