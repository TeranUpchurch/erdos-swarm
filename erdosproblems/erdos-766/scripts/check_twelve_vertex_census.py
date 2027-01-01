"""Check the 6-by-6 part of the twelve-vertex comparison in partial.md."""

from collections import Counter
from itertools import combinations, permutations

SIDE = 6
EDGES = 25
MASKS = sorted(range(1 << SIDE), key=lambda mask: (mask.bit_count(), mask))
ROW_PERMUTATIONS = tuple(permutations(range(SIDE)))
FOUR_ROWS = tuple(
    sum(1 << row for row in rows) for rows in combinations(range(SIDE), 4)
)


def contains_cube_cone(columns):
    for rows in FOUR_ROWS:
        restricted = [column & rows for column in columns]
        triples = {column for column in restricted if column.bit_count() == 3}
        if rows in restricted and len(triples) == 4:
            return True
    return False


def transpose(columns):
    return [
        sum(((column >> row) & 1) << index for index, column in enumerate(columns))
        for row in range(SIDE)
    ]


def canonicalize_rows(columns):
    return min(
        tuple(
            sorted(
                sum(((column >> old) & 1) << new for new, old in enumerate(order))
                for column in columns
            )
        )
        for order in ROW_PERMUTATIONS
    )


def survivors(first=0, columns=(), remaining=EDGES):
    if len(columns) == SIDE:
        if remaining == 0 and not contains_cube_cone(transpose(columns)):
            yield columns
        return

    slots = SIDE - len(columns)
    for index in range(first, len(MASKS)):
        column = MASKS[index]
        degree = column.bit_count()
        if slots * degree > remaining:
            break
        if degree + (slots - 1) * SIDE < remaining:
            continue
        if any(
            (column & left & right).bit_count() >= 3
            for left, right in combinations(columns, 2)
        ):
            continue
        extension = (*columns, column)
        if len(extension) >= 5 and contains_cube_cone(extension):
            continue
        yield from survivors(index, extension, remaining - degree)


def main():
    counts = Counter(canonicalize_rows(columns) for columns in survivors())
    expected = {(15, 23, 43, 51, 60, 61): 90, (15, 23, 43, 53, 57, 62): 72}
    assert counts == expected, counts
    for masks, count in sorted(counts.items()):
        print(f"{masks}: {count} sorted-column matrices")


if __name__ == "__main__":
    main()
