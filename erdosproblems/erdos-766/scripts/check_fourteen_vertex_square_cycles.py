"""Verify the fourteen-vertex pattern census and the square-cycle exclusions.

The two patterns surviving the arithmetic test are excluded geometrically
in the companion section of partial.md.
"""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations

ORDER = 7
MASKS = {
    degree: tuple(mask for mask in range(1 << ORDER) if mask.bit_count() == degree)
    for degree in range(4, 8)
}
EXCEPTIONAL = {
    (15, 23, 43, 89, 101, 115, 126),
    (15, 31, 51, 101, 106, 118, 121),
}


def transpose(columns):
    return tuple(
        sum(1 << j for j, mask in enumerate(columns) if mask >> i & 1)
        for i in range(ORDER)
    )


def has_cube_cone(columns):
    for rows in MASKS[4]:
        restrictions = {column & rows for column in columns}
        if rows in restrictions and sum(x.bit_count() == 3 for x in restrictions) == 4:
            return True
    return False


def has_cycle_of_five_triples(columns):
    for root in columns:
        for rows in MASKS[5]:
            if root & rows != rows:
                continue
            holes = {rows ^ (column & rows) for column in columns
                     if (column & rows).bit_count() == 3}
            for cycle in combinations(holes, 5):
                if all(sum(mask >> i & 1 for mask in cycle) == 2
                       for i in range(ORDER) if rows >> i & 1):
                    return True
    return False


def surviving_columns(degrees):
    def search(columns, pair_intersections):
        size = len(columns)
        if size == ORDER:
            rows = transpose(columns)
            if any(row.bit_count() < 4 for row in rows):
                return
            if has_cube_cone(rows):
                return
            if has_cycle_of_five_triples(columns) or has_cycle_of_five_triples(rows):
                return
            yield columns
            return

        degree = degrees[size]
        first = columns[-1] if degrees[size - 1] == degree else 0
        remaining = ORDER - size - 1
        for column in MASKS[degree]:
            if column < first:
                continue
            if any((column & pair).bit_count() >= 3 for pair in pair_intersections):
                continue
            extension = (*columns, column)
            if len(extension) >= 5 and has_cube_cone(extension):
                continue
            if any(sum(mask >> i & 1 for mask in extension) + remaining < 4
                   for i in range(ORDER)):
                continue
            yield from search(
                extension, (*pair_intersections, *(column & old for old in columns))
            )

    # Relabel rows so that a largest column has the smallest mask of its size.
    return search(((1 << degrees[0]) - 1,), ())


def census():
    from itertools import permutations

    pending = {
        tuple(sorted(columns))
        for degrees in ((7, 4, 4, 4, 4, 4, 4),
                        (6, 5, 4, 4, 4, 4, 4),
                        (5, 5, 5, 4, 4, 4, 4))
        for columns in surviving_columns(degrees)
    }
    transforms = [
        tuple(sum(1 << j for j, i in enumerate(order) if mask >> i & 1)
              for mask in range(1 << ORDER))
        for order in permutations(range(ORDER))
    ]
    while pending:
        columns = min(pending)
        opposite = transpose(columns)
        orbit = {
            tuple(sorted(transform[mask] for mask in side))
            for side in (columns, opposite)
            for transform in transforms
        }
        yield min(orbit)
        pending.difference_update(orbit)


def add(left, right):
    return tuple(x + y for x, y in zip(left, right))


def subtract(left, right):
    return tuple(x - y for x, y in zip(left, right))


def negate(vector):
    return tuple(-x for x in vector)


def reduce_form(span, form):
    for pivot, row in span:
        coefficient = form[pivot]
        if coefficient:
            form = subtract(form, tuple(coefficient * entry for entry in row))
    return form


def extend_span(span, form):
    reduced = reduce_form(span, form)
    pivot = next((j for j, value in enumerate(reduced) if value), None)
    if pivot is None:
        return span
    row = tuple(Fraction(value, reduced[pivot]) for value in reduced)
    updated = []
    for index, old in span:
        coefficient = old[pivot]
        if coefficient:
            old = subtract(old, tuple(coefficient * entry for entry in row))
        updated.append((index, old))
    return tuple(sorted((*updated, (pivot, row))))


def edge_exponents(columns):
    edges = [(i, j) for i, j in product_indices() if columns[j] >> i & 1]
    adjacency = [[] for _ in range(2 * ORDER)]
    for i, j in edges:
        adjacency[i].append(j + ORDER)
        adjacency[j + ORDER].append(i)
    queue = [0]
    seen = {0}
    tree = set()
    for i in queue:
        for j in adjacency[i]:
            if j in seen:
                continue
            seen.add(j)
            queue.append(j)
            tree.add((i, j - ORDER) if i < ORDER else (j, i - ORDER))
    assert len(seen) == 2 * ORDER
    variables = sorted(set(edges) - tree)
    return {
        edge: tuple(int(other == edge) for other in variables)
        for edge in edges
    }


def product_indices():
    return ((i, j) for i in range(ORDER) for j in range(ORDER))


def square_data(exponents):
    adjacency = {}
    squares = []
    for i, k in combinations(range(ORDER), 2):
        for j, ell in combinations(range(ORDER), 2):
            corners = ((i, j), (k, ell), (i, ell), (k, j))
            if any(edge not in exponents for edge in corners):
                continue
            first = add(exponents[i, j], exponents[k, ell])
            second = add(exponents[i, ell], exponents[k, j])
            row_pair, col_pair = (0, i, k), (1, j, ell)
            label = len(squares)
            squares.append((row_pair, col_pair, add(first, second),
                            subtract(first, second)))
            adjacency.setdefault(row_pair, []).append((col_pair, label))
            adjacency.setdefault(col_pair, []).append((row_pair, label))
    return squares, adjacency


def fundamental_cycles(squares, adjacency):
    unseen = set(adjacency)
    while unseen:
        root = min(unseen)
        unseen.remove(root)
        parent = {root: (None, None)}
        queue = [root]
        tree = set()
        for vertex in queue:
            for neighbor, edge in adjacency[vertex]:
                if neighbor in unseen:
                    unseen.remove(neighbor)
                    queue.append(neighbor)
                    parent[neighbor] = (vertex, edge)
                    tree.add(edge)

        def path(first, last):
            prefixes = {first: []}
            left = []
            while parent[first][0] is not None:
                first, edge = parent[first]
                left.append(edge)
                prefixes[first] = left[:]
            right = []
            while last not in prefixes:
                last, edge = parent[last]
                right.append(edge)
            return prefixes[last] + right[::-1]

        for edge, (first, last, _, _) in enumerate(squares):
            if first in parent and edge not in tree:
                cycle = path(first, last) + [edge]
                assert len(cycle) % 2 == 0
                yield cycle[::2], cycle[1::2]


def has_square_cycle_solution(columns):
    exponents = edge_exponents(columns)
    zero = tuple(0 for _ in next(iter(exponents.values())))
    squares, adjacency = square_data(exponents)
    cycles = list(fundamental_cycles(squares, adjacency))

    span = ()
    for left, right in cycles:
        equation = zero
        for edge in left:
            equation = add(equation, squares[edge][2])
        for edge in right:
            equation = subtract(equation, squares[edge][2])
        span = extend_span(span, equation)

    @lru_cache(None)
    def feasible(span):
        forms = tuple(reduce_form(span, square[3]) for square in squares)
        if zero in forms:
            return False
        canonical = tuple(min(form, negate(form)) for form in forms)
        unmatched = None
        for left, right in cycles:
            first = Counter(canonical[edge] for edge in left)
            second = Counter(canonical[edge] for edge in right)
            first, second = first - second, second - first
            if not first:
                if sum(canonical[e] != forms[e] for e in left + right) % 2:
                    return False
            elif unmatched is None or len(second) < len(unmatched[1]):
                unmatched = (first, second)

        if unmatched is None:
            return True
        first, second = unmatched
        x = min(first)
        for y in second:
            if feasible(extend_span(span, subtract(x, y))):
                return True
            if feasible(extend_span(span, add(x, y))):
                return True
        return False

    return feasible(span)


def main():
    patterns = sorted(census())
    assert len(patterns) == 18, patterns
    survivors = set()
    for columns in patterns:
        feasible = has_square_cycle_solution(columns)
        print(columns, "needs geometry" if feasible else "excluded", flush=True)
        if feasible:
            survivors.add(columns)
    assert survivors == EXCEPTIONAL, survivors


if __name__ == "__main__":
    main()

