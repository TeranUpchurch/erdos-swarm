"""Check the explicit K4,4 in a characteristic-two norm-graph quotient."""

from itertools import product


def verify(field_order, reduction):
    def multiply(a, b):
        value = 0
        while b:
            if b & 1:
                value ^= a
            b >>= 1
            a <<= 1
            if a & field_order:
                a ^= reduction
        return value

    def square(a):
        return multiply(a, a)

    def inverse(a):
        return next(b for b in range(1, field_order) if multiply(a, b) == 1)

    nu = next(
        value for value in range(field_order)
        if all(square(s) ^ s != value for s in range(field_order))
    )

    def norm(x, y):
        return square(x) ^ multiply(x, y) ^ multiply(nu, square(y))

    def orbit(point, scalar):
        return point[0] & ~1, point[1], scalar

    def adjacent(first, second):
        x, y, a = first
        u, v, b = second
        level = multiply(a, b)
        return any(norm(x ^ u ^ shift, y ^ v) == level for shift in (0, 1))

    checked = 0
    for t, s in product(range(2, field_order), repeat=2):
        if s in (t, t ^ 1):
            continue
        k = 1 ^ inverse(t)
        u = multiply(nu, t)
        rows = [
            orbit((0, 0), 1),
            orbit((s, 0), 1),
            orbit((0, t), 1),
            orbit((multiply(u, inverse(k)), multiply(s ^ 1, inverse(k))),
                  1 ^ inverse(square(k))),
        ]
        columns = []
        for y, branch in product((s, s ^ 1), (0, 1)):
            x = u ^ (multiply(1 ^ t ^ y, inverse(t)) if branch else 0)
            columns.append(orbit((x, y), norm(x, y)))
        assert len(set(rows + columns)) == 8
        assert all(z[2] != 0 for z in rows + columns)
        assert all(adjacent(row, column) for row, column in product(rows, columns))
        checked += 1
    print(f"q={field_order}: {checked} parameter pairs give K4,4")


if __name__ == "__main__":
    for q, polynomial in ((8, 0b1011), (16, 0b10011), (32, 0b100101)):
        verify(q, polynomial)
