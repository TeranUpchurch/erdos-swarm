# Scan the region needed at target t (r=9): B_res and C (see notes round 6). usage: python scanR.py t part secs
# B_res: p in [lam,b], q,r <= min(h(p), 2-t-2p).  C: p in (t/2,lam], q,r in [0,t/2] U [p,h(p)].
# lam=(2-t)/3, b=1-2t/3, h(p)=1-t/2-p/2.  Each profile: static 6 rows, else search a request for one adaptive member.
import sys, time, random
import ex4
from search4 import static6, run
t, part, secs = float(sys.argv[1]), sys.argv[2], float(sys.argv[3])
lam = (2-t)/3; b = 1-2*t/3; h = lambda p: 1-t/2-p/2
pts = []
if part == 'B':
    for p in [lam, (2*lam+b)/3, (lam+2*b)/3, b]:
        M = min(h(p), 2-t-2*p)
        vals = sorted({0, 0.02, M/2, M})
        for q in vals:
            for r in vals:
                if r <= q: pts.append((r, q, p))
else:
    for p in [t/2+0.01, (t/2+lam)/2, lam]:
        vals = sorted({0, 0.02, t/4, t/2, p, h(p)})
        for q in vals:
            for r in vals:
                if r <= q and q+r <= 1: pts.append((r, q, p))
rng = random.Random(0); bad = []
for P in pts:
    t0 = time.time()
    s6 = static6(P, t)
    if s6 is not None and s6 <= t+1e-9:
        print([round(x, 4) for x in P], 'static', s6, flush=True); continue
    R, f = run(P, t, secs, rng, t)
    if R: print([round(x, 4) for x in P], 'adapt', [round(x, 3) for x in R], round(time.time()-t0), flush=True)
    else: print([round(x, 4) for x in P], 'FAIL static', s6, round(time.time()-t0), flush=True); bad.append(P)
print('done', part, 'bad', [[round(x, 4) for x in P] for P in bad])
