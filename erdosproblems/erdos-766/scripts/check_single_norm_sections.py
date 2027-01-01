"""Check the four-point sections of one norm circle at q=8,32,128."""

from collections import defaultdict


def four_point_sections(q, modulus):
    def multiply(a, b):
        result = 0
        while b:
            if b & 1:
                result ^= a
            b >>= 1
            a <<= 1
            if a & q:
                a ^= modulus
        return result

    table = [[multiply(a, b) for b in range(q)] for a in range(q)]
    assert all(1 in row for row in table[1:])
    squares = [table[a][a] for a in range(q)]
    b_for_constant = {table[squares[b]].index(1): b for b in range(1, q)}
    count = 0
    for t in range(q):
        quadratic = squares[t] ^ t
        constant = squares[squares[t]] ^ t ^ 1
        buckets = defaultdict(list)
        for z in range(q):
            value = (squares[squares[z]] ^ table[squares[z]][z]
                     ^ table[quadratic][squares[z] ^ z] ^ constant)
            buckets[value].append(z)
        for value, roots in buckets.items():
            if value == 0 or len(roots) != 4:
                continue
            b = b_for_constant[value]
            a = table[t][b]
            for z in roots:
                x = table[b][squares[z] ^ table[t][z] ^ quadratic]
                y = table[b][z]
                assert squares[x] ^ table[x][y] ^ squares[a] ^ table[a][b] ^ squares[b] == 1
                assert squares[y] ^ table[b][x] ^ table[a][y] ^ squares[a] ^ table[a][b] == 0
            count += 1
    print(f"q={q}: {count} four-point norm-one sections")
    return count


if __name__ == "__main__":
    cases = ((8, 0b1011, 0), (32, 0b100101, 30), (128, 0b10000011, 630))
    for q, polynomial, expected in cases:
        count = four_point_sections(q, polynomial)
        if expected is not None:
            assert count == expected
        if q >= 32:
            assert count >= 2
