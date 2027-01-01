"""Verify the five-block family in the three-norm cap at q=8."""

from collections import Counter
from itertools import product

from check_baer_odd_dependency import multiply, trace


def check():
    order = 64
    table = [[multiply(a, b) for b in range(order)] for a in range(order)]
    inverses = [0] + [table[a].index(1) for a in range(1, order)]
    delta = next(a for a in range(order) if trace(a) == 1)
    omega = next(a for a in range(order) if table[a][a] ^ a == 1)
    levels = {1, omega, omega ^ 1}

    def add(left, right):
        return left[0] ^ right[0], left[1] ^ right[1]

    def scale(value, point):
        return table[value][point[0]], table[value][point[1]]

    def extension_multiply(left, right):
        a, b = left
        c, d = right
        bd = table[b][d]
        return (table[a][c] ^ table[delta][bd],
                table[a][d] ^ table[b][c] ^ bd)

    def norm(point):
        a, b = point
        return table[a][a] ^ table[a][b] ^ table[delta][table[b][b]]

    def inverse(point):
        value = norm(point)
        assert value
        return scale(inverses[value], (point[0] ^ point[1], point[1]))

    def is_collinear(block):
        first, second, *rest = block
        da, db = add(first, second)
        for point in rest:
            ea, eb = add(first, point)
            if table[da][eb] != table[db][ea]:
                return False
        return True

    a = omega
    b = omega ^ 1
    alpha = table[a][inverses[b]]
    beta = table[b][inverses[a]]
    norm_one = [
        point for point in product(range(order), repeat=2) if norm(point) == 1
    ]
    blocks = Counter()
    configurations = set()
    for gamma, z in product(norm_one, range(order)):
        x, y = scale(a, gamma), scale(b, gamma)
        p0, p1, p2, p3 = [
            extension_multiply(gamma, add((1, 0), inverse((z ^ shift, 1))))
            for shift in (0, alpha, alpha ^ beta, beta)
        ]
        xp = add(x, add(p0, p1))
        xq = add(x, add(p2, p3))
        yp = add(y, add(p1, p2))
        yq = add(y, add(p3, p0))
        five = [
            (p0, p1, x, xp),
            (p2, p3, x, xq),
            (p1, p2, y, yp),
            (p3, p0, y, yq),
            (xp, xq, yp, yq),
        ]
        assert all(len(set(block)) == 4 and is_collinear(block) for block in five)
        assert all(norm(point) in levels for block in five for point in block)
        counts = Counter(point for block in five for point in block)
        assert len(counts) == 10 and set(counts.values()) == {2}
        canonical = frozenset(frozenset(block) for block in five)
        assert len(canonical) == 5
        configurations.add(canonical)
        blocks.update(canonical)
    assert len(norm_one) == order + 1
    assert sum(blocks.values()) == 5 * order * (order + 1)
    assert max(blocks.values()) <= 16
    print(f"{len(configurations)} five-block dependencies on {len(blocks)} blocks")
    print(f"{max(blocks.values())} maximum parameter incidences per block")


if __name__ == "__main__":
    check()
