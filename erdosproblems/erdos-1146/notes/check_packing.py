"""Finite stress tests for the subspace inequality of packing.md.

Use binary vector spaces to check exact ranks in many tied configurations.
These tests exercise the combinatorics only, not the Diophantine theorem.
"""
from itertools import product, combinations, combinations_with_replacement
from functools import cache
from random import Random


def span(rows):
    out = {0}
    for r in rows:
        out |= {a ^ r for a in out}
    return tuple(sorted(out))


@cache
def spaces(d):
    current = {(0,)}
    for _ in range(d):
        current |= {span((*u, a)) for u in current for a in range(1, 1 << d)}
    return sorted(current)


def rank(rows):
    return len(span(rows)).bit_length() - 1


@cache
def test_bases(n, root):
    # Embed configurations modulo constants by setting the last entry to 0.
    ans = []
    for u in spaces(n - 1):
        dim = len(u).bit_length() - 1
        basis = []
        for x in u:
            if x not in span(basis):
                basis.append(x)
        forms = {
            i: sum((((x >> i) ^ (x >> root)) & 1) << j for j, x in enumerate(basis))
            for i in range(n) if i != root
        }
        good = [c for c in combinations(forms, dim)
                if rank([forms[i] for i in c]) == dim]
        assert good
        ans.append((dim, good))
    return ans


@cache
def slope_values(column):
    bases = test_bases(len(column), column.index(max(column)))
    return tuple((dim, max(sum(column[i] for i in c) for c in good))
                 for dim, good in bases)


def check(cols):
    n = len(cols[0])
    score, size, chosen = -1, 0, None
    for k in range(2, n + 1):
        for subset in combinations(range(n), k):
            z = sum(sum(col[i] for i in subset) - max(col[i] for i in subset)
                    for col in cols)
            if z * size >= score * (k - 1):
                score, size, chosen = z, k - 1, subset
    if size == 1:
        return 0
    data = [slope_values(tuple(col[i] for i in chosen)) for col in cols]
    for triples in zip(*data):
        dim = triples[0][0]
        assert sum(t[1] for t in triples) * size >= dim * score, (cols, chosen, triples)
    return len(data[0])


def main():
    rng = Random(1146)
    cols = list(product(range(3), repeat=4))
    cases = tested = total = 0
    for triple in combinations_with_replacement(cols, 3):
        count = check(triple)
        cases += 1
        tested += bool(count)
        total += count
    for _ in range(2000):
        triple = tuple(tuple(rng.randrange(5) for _ in range(5)) for _ in range(3))
        count = check(triple)
        cases += 1
        tested += bool(count)
        total += count
    print(f"{cases} configurations, {tested} with dimension >= 2, {total} subspace checks")


if __name__ == "__main__":
    main()
