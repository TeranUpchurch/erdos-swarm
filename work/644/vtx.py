# Print the value of every reply vertex (and random mixtures) for a fixed request. usage: python vtx.py T tl nmix lib "p,q,r|R1..R6" ...
import sys, random, time
from lib import Lib, E12
from ad5 import mass, replies
T, tl, nm = float(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]); L = Lib(12, E12, 5, sys.argv[4]); L.newD = []
for q in sys.argv[5:]:
    a, b = q.split('|'); p = tuple(map(float, a.split(','))); m = mass(p); R = [float(x) for x in b.split(',')]; t0 = time.time()
    C = replies(m, R, random.Random(5), nm); out = []
    for i, f in enumerate(C):
        v = L.query(list(f)+[max(0, x-y) for x, y in zip(m, f)], T, tl)[0]; out.append((round(v, 4), i, [round(x, 3) for x in f]))
    # second pass over the bad ones
    out = [(round(min(v, L.query(list(C[i])+[max(0, x-y) for x, y in zip(m, C[i])], T, 2*tl)[0]), 4), i, f) if v > T+1e-6 else (v, i, f) for v, i, f in out]
    out.sort(reverse=True)
    print(p, 'R', R, 'sum %.3f' % sum(R), 'n', len(C), 'bad', sum(o[0] > T+1e-4 for o in out), 'worst', out[:4], 'pats', len(L.pats), 'time %.0f' % (time.time()-t0), flush=True)
    L.save()
