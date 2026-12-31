"""Exact checks for common-labels.md. Desktop Codex, 2026-12-31."""
from math import gcd


def dist(x, n):
    return min(x % n, -x % n)


def check():
    pairs = cycles = 0
    for n in range(2, 401):
        for y in range(n):
            if 8 * dist(y, n) >= n:
                assert 8 * max(dist(2*y, n), dist(3*y, n)) >= n
                pairs += 1
    for p, base in ((2, 3), (3, 2)):
        n = 1
        while n*p <= 70000:
            n *= p
            if n < 128:
                continue
            seen = set()
            for a in range(1, n):
                if a in seen or gcd(a, p) > 1:
                    continue
                orbit = []
                x = a
                while x not in seen:
                    orbit.append(x)
                    seen.add(x)
                    x = base*x % n
                assert x == a and len(orbit)*4 >= n
                for j in (1, 3, 11, 31, 97):
                    if j >= n:
                        continue
                    bad = sum(8*dist(t, n) < n or any(
                        128*j*dist(q*t, n) < n for q in range(1, j+1))
                              for t in orbit)
                    assert 4*bad <= 3*len(orbit)
                    cycles += 1
    print(pairs, "steering cases and", cycles, "orbit tests passed")


if __name__ == "__main__":
    check()
