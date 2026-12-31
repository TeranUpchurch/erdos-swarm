"""Independently check the two containment assertions in Lopez, Lemma 3."""
from fractions import Fraction
from itertools import combinations, permutations


def transpose(pattern):
    return tuple(
        sum(1 << j for j, row in enumerate(pattern) if row & (1 << i))
        for i in range(max(pattern).bit_length())
    )


def has_distinct_columns(choices, used):
    if not choices:
        return True
    return any(
        has_distinct_columns(choices[1:], used | {column})
        for column in choices[0] - used
    )


def contains(rows, pattern, width):
    for assignment in permutations(range(len(rows)), len(pattern)):
        choices = [
            {
                column for column in range(width)
                if all(rows[i] & (1 << column)
                       for i, mask in zip(assignment, pattern)
                       if mask & (1 << required_column))
            }
            for required_column in range(max(pattern).bit_length())
        ]
        if has_distinct_columns(sorted(choices, key=len), set()):
            return True
    return False


def check():
    patterns = {
        13: ((7, 7), (7, 11, 13)),  # K_2,3 and the vertex-deleted cube
        14: ((15, 15), (7, 7, 7), (15, 13, 11), (14, 13, 11, 7)),
    }
    for edges, targets in patterns.items():
        count = 0
        orientations = [p for target in targets for p in (target, transpose(target))]
        for height in range(2, 5):
            width = 9 - height
            for positions in combinations(range(height * width), edges):
                rows = [0] * height
                for position in positions:
                    row, column = divmod(position, width)
                    rows[row] |= 1 << column
                if not any(contains(rows, target, width) for target in orientations):
                    raise AssertionError((edges, height, width, rows))
                count += 1
        print(f"{edges} edges: {count:,} matrices passed")

    x = Fraction(1, 16)
    squared_coefficient = ((4 + 4*x - 8*x*x) / 2)**2 / (2 + x)**3
    if squared_coefficient != Fraction(675, 1331) or squared_coefficient <= Fraction(1, 2):
        raise AssertionError(squared_coefficient)


if __name__ == "__main__":
    check()
