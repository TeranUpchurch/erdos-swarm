"""Independent exhaustive check for the binary lemma in README.md. Python 3."""
from itertools import permutations


def check(m, n):
    domain = range(-n, n+1)
    maps = [(m, 0), (-2, 1)]
    aps = [(a, a+d, a+2*d, a+3*d)
           for a, b in permutations(domain, 2)
           if (d := b-a) and a+3*d in domain]
    pairs = sorted(permutations(domain, 2), key=lambda p: max(map(abs, p)))
    start = {(0, x) for x in domain if x} | {(1, x) for x in domain if x not in (0, 1)}
    copies = []
    for s, t in maps:
        sub = [x for x in domain if s*x+t in domain]
        start.update((x, s*x+t) for x in sub if x != s*x+t)
        copies.extend(((x, y), (s*x+t, s*y+t)) for x, y in permutations(sub, 2))

    def visit(edges):
        while True:
            prev = len(edges)
            if any((y, x) in edges for x, y in edges):
                return 1
            # Transitivity, then equivalence on the two copies.
            after = {x: set() for x in domain}
            for x, y in edges:
                after[x].add(y)
            edges.update((x, z) for x in domain for y in after[x] for z in after[y])
            for e, f in copies:
                if e in edges:
                    edges.add(f)
                if f in edges:
                    edges.add(e)
            # Among the three comparisons at least one must be false.
            for a, b, c, d in aps:
                ab, bc, cd = (a,b) in edges, (b,c) in edges, (c,d) in edges
                if ab and bc:
                    edges.add((d,c))
                if bc and cd:
                    edges.add((b,a))
                if ab and cd:
                    edges.add((c,b))
            if len(edges) == prev:
                break
        for x, y in pairs:
            if (x,y) not in edges and (y,x) not in edges:
                return visit(edges | {(x,y)}) + visit(edges | {(y,x)})
        raise ValueError("Found a consistent order")

    return visit(start)


if __name__ == "__main__":
    for slope, radius in [(2, 9), (-2, 26)]:
        leaves = check(slope, radius)
        print(f"even slope {slope}, radius {radius}: all {leaves} branches contradictory")
