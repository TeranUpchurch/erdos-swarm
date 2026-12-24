# Two anchors E0, E1 with |E0 n E1| = s on n vertices, 7 rows (r = 9): static CP-SAT value.  python two14.py N tl n s1 s2 ...
import sys
from conf14 import completion
N = int(sys.argv[1]); tl = float(sys.argv[2]); n = float(sys.argv[3])
for ss in sys.argv[4:]:
    s = float(ss)
    atoms = [(0, s), (2, 1-s), (1, 1-s), (3, n-2+s)]
    L, plan = completion(atoms, 2, N, tl)
    print('n', n, 's', s, 'value', L, ' B+ (n+1)/4 =', round((n+1)/4, 4), flush=True)
    names = {0: 'E0nE1', 1: 'E0\\E1', 2: 'E1\\E0', 3: 'rest'}
    for a in plan: print('   ', names[a], [(''.join(str(j+2) for j in range(7) if S >> j & 1), m) for S, m in plan[a]])
