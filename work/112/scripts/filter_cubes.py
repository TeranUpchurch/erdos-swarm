"""Keep the B matrices (N+ -> N- arcs) compatible with alpha <= 5:
 (1) no zero row or column: N+(v) u {w} and N-(v) u {u} would be independent 6-sets;
 (2) no two columns with the same single-row support (two vertices of N- whose only N+-neighbour is u
     give (N+ - u) + {w, w'} independent, N- being independent), and likewise for rows."""
import sys
keep = []
for line in open(sys.argv[1]):
    c = int(line.strip(), 16)
    rows = [[(c >> (5 * i + j)) & 1 for j in range(5)] for i in range(5)]
    cols = [[rows[i][j] for i in range(5)] for j in range(5)]
    if any(sum(r) == 0 for r in rows) or any(sum(k) == 0 for k in cols): continue
    sc = [tuple(k) for k in cols if sum(k) == 1]; sr = [tuple(r) for r in rows if sum(r) == 1]
    if len(sc) != len(set(sc)) or len(sr) != len(set(sr)): continue
    keep.append(line.strip())
for k in keep: print(k)
print(len(keep), file=sys.stderr)
