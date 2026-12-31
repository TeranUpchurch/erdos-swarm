"""Exact arithmetic in order-blocks.md. Desktop Codex 2026-12-31."""
from math import gcd


def check(b):
    # Widely spaced binary digits simulate small cross phases.
    orders = [9*b, 20*b, 31*b, 42*b]
    freq = [((1 << b) - 1, d) for d in orders]
    count = 0
    for a, (u, d) in enumerate(freq):
        for z, (v, e) in enumerate(freq):
            if z == a:
                continue
            n = 1 << e
            residue = ((1 << (d-b))*v) % n
            assert (min(residue, n-residue) << (6*b)) < n
            for h in range(1, b+1):
                for j in range(b+1):
                    s = (1 << (d-h))*3**j
                    t = s*v % n
                    assert (min(t, n-t) << (3*b)) < n
                    if z < a:
                        assert t == 0
                    count += 1
        for h in range(3, b.bit_length()+1):
            den = 1 << h
            phases = {u*pow(3, j, den) % den for j in range(b+1)}
            assert len(phases) == den//4
            assert all(gcd(x, den) == 1 for x in phases)
            assert {x % 8 for x in phases} == {u % 8, 3*u % 8}
    return count


if __name__ == "__main__":
    print(sum(check(b) for b in range(4, 33)), "block tests passed")
