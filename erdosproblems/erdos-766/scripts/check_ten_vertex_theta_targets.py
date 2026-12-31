"""Check the 12-edge girth census and doubled-tree obstruction for k=10."""
from collections import Counter
from itertools import combinations, permutations


def row_multisets(height, width, edges, rows=(), start=0):
    if not height:
        if edges == 0:
            yield rows
        return
    for mask in range(start, 1 << width):
        size = mask.bit_count()
        if size > edges or size * height > edges:
            continue
        if edges - size > (height - 1) * width:
            continue
        if all((row & mask).bit_count() <= 1 for row in rows):
            yield from row_multisets(height - 1, width, edges - size, rows + (mask,), mask)


def canonical(rows, width):
    return min(
        tuple(sorted(sum(((row >> column) & 1) << i
                         for i, column in enumerate(order)) for row in rows))
        for order in permutations(range(width))
    )


def theta_of_three_edge_paths():
    return [(0, i) for i in range(2, 6)] + [(i, i + 4) for i in range(2, 6)] + [
        (i, 1) for i in range(6, 10)
    ]


def subdivided_k4(lengths):
    edges = []
    next_vertex = 4
    for (u, v), length in zip(combinations(range(4), 2), (*lengths, *reversed(lengths))):
        for _ in range(length - 1):
            edges.append((u, next_vertex))
            u = next_vertex
            next_vertex += 1
        edges.append((u, v))
    return edges


def bipartition(edges):
    colors = {0: 0}
    while len(colors) < 10:
        for u, v in edges:
            if u in colors:
                colors[v] = 1 - colors[u]
            if v in colors:
                colors[u] = 1 - colors[v]
    assert all(colors[u] != colors[v] for u, v in edges)
    return tuple(tuple(v for v in range(10) if colors[v] == side) for side in (0, 1))


def masks(edges, rows, columns):
    edges = {frozenset(edge) for edge in edges}
    return tuple(sum(1 << j for j, w in enumerate(columns) if {v, w} in edges) for v in rows)


def partitions_into_singles_and_pairs(vertices):
    if not vertices:
        yield ()
        return
    v, *tail = vertices
    for rest in partitions_into_singles_and_pairs(tail):
        yield ((v,),) + rest
    for w in tail:
        for rest in partitions_into_singles_and_pairs([u for u in tail if u != w]):
            yield ((v, w),) + rest


def check_no_tree_quotient(edges, rows, columns):
    for left in partitions_into_singles_and_pairs(rows):
        for right in partitions_into_singles_and_pairs(columns):
            blocks = left + right
            f = {v: i for i, block in enumerate(blocks) for v in block}
            quotient_edges = {frozenset((f[u], f[v])) for u, v in edges}
            # A quotient of a connected graph is connected.
            assert len(quotient_edges) >= len(blocks)


def check():
    targets = [
        theta_of_three_edge_paths(),
        subdivided_k4((2, 2, 2)),
        subdivided_k4((1, 2, 3)),
    ]
    expected = set()
    for edges in targets:
        rows, columns = bipartition(edges)
        check_no_tree_quotient(edges, rows, columns)
        if len(rows) <= len(columns):
            expected.add((len(rows), canonical(masks(edges, rows, columns), len(columns))))
        if len(columns) <= len(rows):
            expected.add((len(columns), canonical(masks(edges, columns, rows), len(rows))))

    shapes = Counter()
    found = set()
    for height in range(2, 6):
        width = 10 - height
        for rows in row_multisets(height, width, 12):
            shapes[height] += 1
            found.add((height, canonical(rows, width)))
    assert found == expected
    print(f"{sum(shapes.values())} square-free row multisets, {len(found)} oriented types")
    print("All target quotients with blocks of size at most two contain cycles")


if __name__ == "__main__":
    check()
