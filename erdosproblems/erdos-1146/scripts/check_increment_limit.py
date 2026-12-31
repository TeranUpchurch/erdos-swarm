"""Exact finite ingredients of increment-limit.md. Desktop Codex, 2026-12-31."""
from random import Random


def labels(n):
    rows = []
    b = 1
    while b <= n:
        row = []
        s = b
        while s <= n:
            row.append(s)
            s *= 2
        rows.append(row)
        b *= 3
    return rows


def detect(k):
    n = 1 << k
    rows = labels(n)
    width = k//4+1
    misses = 0
    for a in range(1, n):
        def hit(s):
            return n <= 8*((s*a) % n) <= 7*n
        for j in range(width):
            if any(hit(s) for s in rows[j]):
                continue
            m = (a*3**j+n//2)//n
            assert 4*abs(a*3**j-m*n) < 3**j
            v = j
            while v and m % 3 == 0:
                m //= 3
                v -= 1
            assert v and all(hit(s) for s in rows[v-1][:width])
            assert len(rows[v-1]) >= width
            misses += 1
            break
    return misses


def drops(k, rng):
    n = 1 << k
    S = sum(labels(n), [])
    f = [0]*n
    for x in range(1, n):
        f[x] = min(f[x-s]+1 for s in S if s <= x)
    # Enforce cyclic wrap inequalities by repeated relaxation.
    for _ in range(max(f)+1):
        for s in S:
            f = [min(x, y+1) for x, y in zip(f, f[-s:]+f[:-s])]
    for a in (1, rng.randrange(1, n, 2)):
        # Pull back along a permutation, testing the corresponding labels.
        values = [f[(a*i) % n] for i in range(n)]
        inv = pow(a, -1, n)
        delta = {}
        for s in S:
            d = s*inv % n
            diff = [x-y for x, y in zip(values, values[d:]+values[:d])]
            assert min(diff) >= -1 and sum(diff) == 0
            delta[s] = diff
        for s in S:
            l = 1
            while s << l <= n:
                tail = sum(t for t in delta[s] if t > 4*l)
                assert (tail << l) <= 2*sum(max(0, t) for t in delta[s << l])
                l += 1


if __name__ == "__main__":
    binary = [i.bit_count() for i in range(1 << 12)]
    for l in (1, 2):
        tail = sum(x-y for x, y in zip(binary, binary[1:]+binary[:1]) if x-y > 4*l)
        step = 1 << l
        total = sum(max(0, x-y) for x, y in zip(binary, binary[step:]+binary[:step]))
        assert 0 < step*tail <= 2*total
    rng = Random(1146)
    print(sum(detect(k) for k in range(4, 17)), "missed rows recovered")
    for k in range(4, 11):
        drops(k, rng)
    print("cyclic distance checks passed")
