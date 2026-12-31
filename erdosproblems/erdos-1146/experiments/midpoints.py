"""Finite shortest-path checks for Erdos 1146. No solution claim."""
from math import comb
from random import Random
from sys import argv


def smooth(n):
    for p in range(n.bit_length()-1):
        h = 1 << p
        while h < n:
            yield h
            h *= 3


def rotate(x, s, n, mask):
    return ((x << s) & mask) | (x >> (n-s))


def expand(x, steps, n, mask):
    y = x
    for s in steps:
        y |= rotate(x, s, n, mask)
    return y


def sample(bits, n, count):
    # Uniform reservoir sample, iterating nonempty bytes only.
    rng = Random(n)
    items = []
    seen = 0
    for i, byte in enumerate(bits.to_bytes(n//8, "little")):
        while byte:
            low = byte & -byte
            y = 8*i + low.bit_length()-1
            seen += 1
            if seen <= count:
                items.append(y)
            else:
                j = rng.randrange(seen)
                if j < count:
                    items[j] = y
            byte ^= low
    return items


def run(k, restrict):
    n = 1 << k
    mask = (1 << n)-1
    s = list(smooth(n))
    q = 1 << (k.bit_length()-1) if restrict else 1
    candidates = mask//((1 << q)-1)
    t = [a for a in s if a % q == 0 and 2*a <= n]
    rev = [n-a for a in t]
    full = pos = neg = 1
    histogram = [1]
    checks = 0
    for dist in range(1, k+1):
        prev = full
        full = expand(full, s, n, mask)
        histogram.append(full.bit_count()-prev.bit_count())
        if dist % 2 == 0:
            r = dist//2
            pos = expand(pos, t, n, mask)
            neg = expand(neg, rev, n, mask)
            sizes = []
            for w in sample((full ^ prev) & candidates, n, 384 if k <= 18 else 96):
                # A midpoint is reachable in r steps and r steps from w.
                # For restricted steps test only offsets divisible by q.
                if w % q:
                    continue
                c = (pos & rotate(neg, w, n, mask)).bit_count()
                if c:
                    if c < comb(2*r, r):
                        raise AssertionError((n, w, r, c))
                    sizes.append(c)
            if sizes:
                checks += len(sizes)
                sizes.sort()
                print(f"k={k} q={q} r={r} offsets={len(sizes)} min={min(sizes)} median={sizes[len(sizes)//2]} bound={comb(2*r,r)}")
        if full == mask:
            break
    if full != mask:
        raise AssertionError(k)
    if not restrict:
        print("layers", k, *histogram)
    return checks


if __name__ == "__main__":
    for mode in (False, True):
        total = sum(run(k, mode) for k in range(5, int(argv[1])+1))
        if total == 0:
            raise AssertionError("no examples")
        print("restricted", mode, "tested", total)
