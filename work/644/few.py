import sys
from static_map import minL
k = int(sys.argv[1]); tl = float(sys.argv[2])
for q in sys.argv[3].split('/'):
    p = tuple(int(z) for z in q.split(','))
    L, lb, opt = minL(k, 6, p, tl)
    print(p, L, lb, opt, '%.4f' % (L/k), flush=True)
