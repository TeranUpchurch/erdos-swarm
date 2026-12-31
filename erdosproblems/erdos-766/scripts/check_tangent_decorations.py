"""Check tangent decorations at q=7 with an exhaustive triple search."""
from itertools import combinations, product


def tangent_graph(include_vertical, include_axis=False):
    q = 7
    nonsquare = 3

    def norm(x, y):
        return (x*x - nonsquare*y*y) % q

    plane = list(product(range(q), repeat=2))
    old = [(scalar, 0, 0, 0) for scalar in range(1, q)]
    old += [
        (scalar*norm(x, y) % q, scalar, scalar*x % q, scalar*y % q)
        for x, y in plane
        for scalar in range(1, q)
    ]
    new = [
        (a, 0, x, y)
        for x, y in plane if norm(x, y) == 1
        for a in range(q)
    ][:q*q - q + 1]
    labels = old + new
    adjacency = [0] * len(labels)
    for first, second in combinations(range(len(labels)), 2):
        a, b, x, y = labels[first]
        c, d, z, w = labels[second]
        pairing = (a*d + b*c - 2*(x*z - nonsquare*y*w)) % q
        antipodal = second < len(old) and all(
            (left + right) % q == 0 for left, right in zip(labels[first], labels[second])
        )
        vertical = include_vertical and first >= len(old) and (x, y) == (z, w)
        axis = include_axis and second < q - 1
        if pairing == 1 or antipodal or vertical or axis:
            adjacency[first] |= 1 << second
            adjacency[second] |= 1 << first
    return adjacency


def contains_fifteen_edge_pattern(adjacency):
    for i, j in combinations(range(len(adjacency)), 2):
        pair_neighbors = adjacency[i] & adjacency[j]
        if pair_neighbors.bit_count() < 4:
            continue
        for k in range(j + 1, len(adjacency)):
            triple_neighbors = pair_neighbors & adjacency[k]
            if triple_neighbors.bit_count() < 4:
                continue
            for fourth, neighbors in enumerate(adjacency):
                if fourth in (i, j, k):
                    continue
                if (triple_neighbors & neighbors).bit_count() < 3:
                    continue
                if (triple_neighbors & ~(1 << fourth)).bit_count() >= 4:
                    return True
    return False


if __name__ == "__main__":
    cases = ((False, False, 9306), (True, False, 9432), (True, True, 9444))
    for include_vertical, include_axis, expected in cases:
        graph = tangent_graph(include_vertical, include_axis)
        assert len(graph) == 343
        assert sum(neighbors.bit_count() for neighbors in graph) // 2 == expected
        assert not contains_fifteen_edge_pattern(graph)
        print(f"q=7, n={len(graph)}, edges={expected}: no fifteen-edge pattern")
