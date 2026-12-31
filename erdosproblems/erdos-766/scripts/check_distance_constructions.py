"""Check small-field witnesses for the two distance construction obstructions."""
from itertools import product
from random import Random


def quadratic_certificates():
    rng = Random(766)
    checked = compatible = 0
    for p in (5, 7, 11):
        points = list(product(range(p), repeat=3))
        for weights in ((1, 1, 1), (1, 1, 2), (1, 2, 3)):
            def norm(v):
                return sum(k * t * t for k, t in zip(weights, v)) % p

            def sub(x, y):
                return tuple((a - b) % p for a, b in zip(x, y))

            for _ in range(150):
                x, y = rng.sample(points, 2)
                r, z = rng.randrange(p), rng.randrange(p)
                s = rng.randrange(1, p)
                direction = sub(y, x)
                w = norm(direction)
                if w == 0:
                    continue
                offset = (w + r - z) * pow(2 * w, -1, p)
                o = tuple((a + offset * b) % p for a, b in zip(x, direction))
                radius = (r - (w + r - z)**2 * pow(4 * w, -1, p)) % p
                discriminant = ((w + r - z)**2 + 4 * w * (s - r)) % p
                circle = [a for a in points if norm(sub(a, x)) == r and norm(sub(a, y)) == z]
                assert all(norm(sub(a, o)) == radius for a in circle)
                displacements = [t for t in range(1, p) if w * t * t % p == 4 * (s - radius) % p]
                assert bool(displacements) == any(t*t % p == discriminant for t in range(1, p))
                if displacements and radius:
                    offset = displacements[0] * pow(2, -1, p)
                    old = [tuple((a + sign * offset * b) % p for a, b in zip(o, direction))
                           for sign in (-1, 1)]
                    assert len(circle) >= 4 and not set(old) & set(circle)
                    assert all(norm(sub(a, c)) == s for a, c in product(circle, old))
                    compatible += 1
                checked += 1
    print(f"{checked:,} nonisotropic sphere pairs, {compatible} complete biclique certificates")


def cubic_certificates():
    # The polynomial basis satisfies X^3 + a*X + b = 0.
    data = [
        (5, 1, 1, 3, [(1, 0, 3), (1, 1, 0), (2, 1, 1), (3, 4, 2)]),
        (7, 0, 2, 4, [(1, 1, 4), (1, 2, 2), (1, 4, 1), (2, 1, 2)]),
        (11, 1, 4, 4, [(3, 8, 3), (4, 6, 9), (4, 8, 0), (7, 3, 2)]),
        (13, 0, 2, 4, [(7, 0, 12), (8, 0, 12), (11, 0, 12), (2, 0, 3)]),
        (17, 1, 3, 8, [(4, 6, 16), (4, 14, 15), (9, 14, 6), (8, 3, 13)]),
    ]
    for p, a, b, last_row, columns in data:
        assert all((u**3 + a*u + b) % p for u in range(p))
        rows = [(0, 0, j) for j in (0, 1, 2, last_row)]
        assert len(set(rows + columns)) == 8

        def norm(point):
            x, y, z = point
            d, e, f = -b*z, x-a*z, y
            g, h, i = -b*y, -a*y-b*z, x-a*z
            return (x*(e*i-f*h) - d*(y*i-z*h) + g*(y*f-z*e)) % p

        edge_count = sum(norm(tuple((u-v) % p for u, v in zip(row, column))) in (1, p-1)
                         for row, column in product(rows, columns))
        assert edge_count >= 15, (p, edge_count)
    print("Cubic norm witnesses verified at primes 5, 7, 11, 13, 17")


if __name__ == "__main__":
    quadratic_certificates()
    cubic_certificates()
