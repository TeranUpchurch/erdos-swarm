# Round 10: static six-row values (lib.py pattern library + local search; upper bounds).  Patterns saved to map10_<id>.pkl
# usage: map10.py id secs target tl plist qlist rlist   (points with p>=q>=r unless id ends with x; sorted output)
import sys, time, pickle, random
from lib import *
idn = sys.argv[1]; secs = float(sys.argv[2]); tg = float(sys.argv[3]); tl = float(sys.argv[4])
A = [[float(x) for x in a.split(',')] for a in sys.argv[5:8]]
L = Lib(6, E6, 6, 'map10_lib_%s.pkl' % idn); L.rng = random.Random(len(L.pats)); T0 = time.time()
if not L.pats:
    import glob
    from eng8 import minimal
    seen = set()
    for f in ['stat9_pts.pkl', 'stat9_HH.pkl', 'stat9_LL.pkl', 'stat9_LH.pkl', 'stat9_B.pkl', 'lib10_S_light.pkl', 'lib10_S_LH.pkl', 'lib10_S_LL.pkl', 'lib10_S_B.pkl', 'lib10_S_HH.pkl']:
        for pat in pickle.load(open(f, 'rb')):
            fam = tuple(sum(1 << S for S in ms) for ms in pat)
            if len(fam) == 6 and fam not in L.key: L.key.add(fam); L.pats.append(fam)
    L.reset()
out = {}
for p in A[0]:
    for q in A[1]:
        if q > p+1e-9 and not idn.endswith('x'): continue
        for r in A[2]:
            if r > q+1e-9 or time.time()-T0 > secs: continue
            m = [r, q, p, 1-p-q, 1-p-r, 1-q-r]
            if min(m) < -1e-9: continue
            v, bi, _ = L.query([max(0, x) for x in m], tg, tl); out[p, q, r] = v
        row = [(r, out[p, q, r]) for r in A[2] if (p, q, r) in out]
        if row: print('p %.3f q %.3f |' % (p, q), ' '.join('%.3f:%.4f%s' % (r, v, '*' if v > tg+1e-6 else ' ') for r, v in row), flush=True)
L.save(); print('pats', len(L.pats), 'time', round(time.time()-T0))
