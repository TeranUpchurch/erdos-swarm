"""Check the integer reconstruction at a witness, desktop Codex, 2026-12-31."""
from fractions import Fraction as F


def norm(x):
    return abs(x-round(x))


def check(L):
    # Phases are represented modulo 6^L since the witness has that factor.
    tested = passed = 0
    for integer in range(6**L):
        for rem in range(-16, 17):
            t = integer+F(rem, 1 << (L+5))
            tested += 1
            if any(16*norm(t*(1 << i)) > 1 for i in range(L+1)):
                continue
            if any(16*norm(t/base**i) > 1 for base in (2, 3) for i in range(1, L+1)):
                continue
            assert round(t) % 6**L == 0
            assert norm(t)*16*2**L <= 1
            for i in range(-L, L+1):
                for j in range(-L, L+1):
                    if 2**abs(i)*3**abs(j) <= 2**L:
                        assert 16*norm(t*F(2)**i*F(3)**j) <= 1
            passed += 1
    assert passed == 5
    return tested


if __name__ == "__main__":
    print(sum(check(L) for L in range(1, 5)), "phase grids checked")
