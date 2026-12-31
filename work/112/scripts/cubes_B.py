"""Canonical 5x5 0/1 matrices up to row permutations, column permutations and transposition
(reversing every arc swaps N+ and N-), with at most MAXE ones. Prints one hex code per line
(bit 5*i+j = row i, column j), sorted by number of ones."""
import itertools, sys
MAXE = int(sys.argv[1]) if len(sys.argv) > 1 else 25
perms = list(itertools.permutations(range(5)))
def code(rows):
    return sum(1 << (5 * i + j) for i in range(5) for j in range(5) if rows[i][j])
def canon(rows):
    best = None
    for T in (rows, [list(c) for c in zip(*rows)]):
        for pc in perms:
            R = sorted(tuple(r[pc[j]] for j in range(5)) for r in T)
            c = code(R)
            if best is None or c < best: best = c
    return best
seen = set()
# rows as 5-bit integers, nondecreasing to cut row permutations
for rws in itertools.combinations_with_replacement(range(32), 5):
    rows = [[(r >> j) & 1 for j in range(5)] for r in rws]
    if sum(map(sum, rows)) > MAXE: continue
    seen.add(canon(rows))
out = sorted(seen, key=lambda c: (bin(c).count('1'), c))
for c in out: print('%x' % c)
print(len(out), file=sys.stderr)
