"""Keep the B matrices (N+ -> N- arcs) compatible with alpha <= 5.
N+(v) and N-(v) are independent 5-sets. For Y a set of N- vertices, (N+ - N_B(Y)) u Y is independent,
so alpha <= 5 forces |N_B(Y)| >= |Y| for every Y: Hall's condition, i.e. B has a perfect matching.
(This subsumes "no zero row/column" and the single-support conditions.)"""
import sys, itertools
keep = []
for line in open(sys.argv[1]):
    c = int(line.strip(), 16)
    rows = [[(c >> (5 * i + j)) & 1 for j in range(5)] for i in range(5)]
    if any(all(rows[i][p[i]] for i in range(5)) for p in itertools.permutations(range(5))):
        keep.append(line.strip())
for k in keep: print(k)
print(len(keep), file=sys.stderr)
