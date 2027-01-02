"""Verify the 84-vertex additive quotient in the #766 partial results."""

from itertools import combinations

FIELD_ORDER = 32
MODULUS = 0b100101
SUBGROUP = frozenset(range(8))
BASE = (
    0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 14, 15, 16, 19, 21, 22, 25, 26, 28, 31,
)


def multiply(left, right):
    value = 0
    while right:
        if right & 1:
            value ^= left
        right >>= 1
        left <<= 1
        if left & FIELD_ORDER:
            left ^= MODULUS
    return value


def graph():
    heights = sorted(
        {min(value ^ shift for shift in SUBGROUP) for value in range(FIELD_ORDER)}
    )
    labels = tuple((base, height) for base in BASE for height in heights)
    adjacency = [0] * len(labels)
    for left, right in combinations(range(len(labels)), 2):
        x, u = labels[left]
        y, v = labels[right]
        if (multiply(x, y) ^ u ^ v) in SUBGROUP:
            adjacency[left] |= 1 << right
            adjacency[right] |= 1 << left
    return adjacency


def main():
    adjacency = graph()
    edge_count = sum(neighbors.bit_count() for neighbors in adjacency) // 2
    assert (len(adjacency), edge_count) == (84, 870)
    for rows in combinations(range(len(adjacency)), 3):
        left, middle, right = rows
        shared = adjacency[left] & adjacency[middle] & adjacency[right]
        if shared.bit_count() < 4:
            continue
        for fourth, neighbors in enumerate(adjacency):
            if fourth in rows:
                continue
            available = shared & ~(1 << fourth)
            if available.bit_count() >= 4 and (available & neighbors).bit_count() >= 3:
                raise AssertionError(f"Fifteen-edge witness through rows {rows + (fourth,)}")
    print(f"{len(adjacency)} vertices, {edge_count} edges, no K4,4 minus one edge")


if __name__ == "__main__":
    main()
