"""Verify an odd incidence dependency in the q=8 Baer-subline blocks."""
from collections import Counter


def multiply(a, b):
    """Products in F_64 with defining polynomial X^6 + X + 1."""
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a & 64:
            a ^= 67
    return result


def trace(x):
    result = x
    for _ in range(5):
        x = multiply(x, x)
        result ^= x
    assert result in (0, 1)
    return result


def check():
    table = [[multiply(a, b) for b in range(64)] for a in range(64)]
    assert all(1 in row for row in table[1:])
    delta = next(i for i in range(64) if trace(i) == 1)
    omega = next(a for a in range(2, 64) if table[a][a] ^ a == 1)
    levels = {1, omega, omega ^ 1}
    cap = {(0, 0)} | {
        (a, b) for a in range(64) for b in range(64)
        if table[a][a] ^ table[a][b] ^ table[delta][table[b][b]] in levels
    }

    # Each pair is a slope and intercept. None denotes a vertical line.
    certificates = [
        (0, 3), (0, 25), (0, 50), (1, 38), (14, 20), (15, 13),
        (22, 28), (22, 34), (23, 59), (24, 61), (25, 36),
        (25, 44), (None, 38),
    ]
    counts = Counter()
    for slope, intercept in certificates:
        if slope is None:
            block = {point for point in cap if point[0] == intercept}
        else:
            square = table[slope][slope]
            fourth = table[square][square]
            assert table[fourth][fourth] == slope
            block = {(a, b) for a, b in cap if b ^ table[slope][a] == intercept}
        assert len(block) == 4, (slope, intercept, block)
        counts.update(block)
    assert len(certificates) % 2 == 1
    assert all(count == 2 for count in counts.values())
    print(f"{len(certificates)} blocks and {len(counts)} labels give an odd dependency.")


if __name__ == "__main__":
    check()
