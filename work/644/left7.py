# Round 7: which profiles of B_res u C (target t) are NOT covered by light (Thm C), K1, K2, static 6 rows?
# usage: python left7.py t step tl
import sys, itertools, time
from search4 import static6
t = float(sys.argv[1]); step = float(sys.argv[2]); tl = float(sys.argv[3])
lam = (2-t)/3; b = 1-2*t/3; h = lambda p: 1-t/2-p/2
def K1(x, s): return x+s <= t+1e-12 and x <= (3*t-1)/2+1e-12 and s <= t-1/3+1e-12
def K2(x, s): return x+s >= t-1e-12 and x <= (3*t-1)/2+1e-12 and 4*x+3*s <= 7*t-2+1e-12 and 2*x+3*s <= 4*t-1+1e-12
def light(P): return max(P) <= t/2+1e-12
def kwin(P):
    for i in range(3):
        x = P[i]; s = sum(P)-x
        if K1(x, s) or K2(x, s): return 'K1' if K1(x, s) else 'K2'
    return None
pts = set()
n = int(round(1/step))
for i in range(n+1):
    p = t/2+(b-t/2)*i/n
    if p >= lam:
        M = 2-t-2*p; vals = [M*j/n for j in range(n+1)]
    else:
        vals = [t/2*j/n for j in range(n+1)] + [p+(h(p)-p)*j/n for j in range(n+1)]
    for q in vals:
        for r in vals:
            if r <= q+1e-12: pts.add((round(p, 5), round(q, 5), round(r, 5)))
pts = sorted(pts); print(len(pts), 'points')
par = int(sys.argv[4]) if len(sys.argv) > 4 else -1
if par >= 0: pts = pts[par::2]
left = []
T0 = time.time()
for ii, P in enumerate(pts):
    if ii % 20 == 0: print('..', ii, round(time.time()-T0), flush=True)
    if light(P): continue
    if kwin(P): continue
    v = static6(P, t, tl=tl)
    if v is not None and v <= t+1e-9: continue
    left.append((P, v)); print('LEFT', P, v, flush=True)
print('left', len(left), 'of', len(pts), round(time.time()-T0))
