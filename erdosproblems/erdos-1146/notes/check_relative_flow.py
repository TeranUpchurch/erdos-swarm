"""Exhaustive finite tests of the alternating path and relative supply arguments."""
from itertools import permutations, product


def test():
    cases = forced = strict = tests = 0
    vertices = range(3)
    masks = [frozenset(i for i in vertices if mask >> i & 1) for mask in range(8)]
    for matrix in product(range(3), repeat=9):
        # 0 absent, 1 free, 2 expensive. Unit supplies and capacities.
        feasible = [p for p in permutations(vertices)
                    if all(matrix[3*i+p[i]] for i in vertices)]
        if not feasible:
            continue
        cases += 1
        p = min(feasible, key=lambda p: sum(matrix[3*i+p[i]] for i in vertices))
        initial = {i for i in vertices if matrix[3*i+p[i]] == 2}
        forced += bool(initial)
        reached = initial.copy()
        def targets(a, free):
            return {j for i in a for j in vertices
                    if matrix[3*i+j] in ((1,) if free else (1, 2))}
        while True:
            dest = targets(reached, True)
            more = {i for i in vertices if p[i] in dest} - reached
            if not more:
                break
            reached.update(more)
        assert len(dest) <= len(reached)
        strict += len(reached) > len(initial)
        # Reference rate 5/4 and actual supply 1, multiplied by four.
        deficit = max(5*len(a)-4*len(targets(a, True)) for a in masks)
        assert len(reached) <= deficit
        for a in masks:
            required = targets(a, False)
            for b in masks:
                if required <= b:
                    incoming = sum(i not in a and p[i] in b for i in vertices)
                    assert incoming <= len(b)-len(a)
                    tests += 1
    print(cases, forced, strict, tests)
    assert forced and strict


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    test()
