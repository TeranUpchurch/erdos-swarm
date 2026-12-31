"""Exact arithmetic for edge-detection.md, desktop Codex 2026-12-31."""
from math import gcd


def periods(p, q):
    checked = 0
    for h in range(1, 12):
        n = p**h
        period = (1 << max(0, h-2)) if p == 2 else 2*3**(h-1)
        if p == 2 and h == 2:
            period = 2
        seen = set()
        for m in range(1, n):
            if m in seen or gcd(m, p) > 1:
                continue
            x = m
            hits = 0
            for _ in range(period):
                assert x not in seen
                seen.add(x)
                hits += 16*min(x, n-x) >= n
                x = x*q % n
            assert x == m and 2*hits >= period
            checked += 1
        assert len(seen) == n-n//p
    return checked


def geometry(k):
    n = 1 << k
    labels = []
    a = 1
    while a <= n:
        s = a
        while s <= n:
            labels.append(s)
            s *= 2
        a *= 3
    for m in range(1, n):
        corners = set()
        for s in labels:
            nearest = (m*s+n//2)//n
            err = abs(m*s-n*nearest)
            if 4*err >= n or s == n:
                continue
            d = s//gcd(nearest, s)
            if d == 1 or d in corners:
                continue
            corners.add(d)
            pred = d//(2 if d % 2 == 0 else 3)
            r = pred*m % n
            assert 4*min(r, n-r) >= n
        assert len(corners) <= 2*sum(4*min(m*s % n, n-m*s % n) >= n for s in labels)
    return n-1


if __name__ == "__main__":
    print(periods(2, 3)+periods(3, 2), "unit orbits passed")
    print(sum(geometry(k) for k in range(3, 14)), "frequency checks passed")
