# adv4 with the exact CP-SAT evaluator. usage: python adv4x.py t p1,p2,p3 r0,..,r5 [tl]
import sys, time
from adv4 import E12, masses, vertices
from ex4 import solve
def value(p, R, t, tl=8.0, verbose=False, stop=True):
    m = masses(p); u = [max(0.0, m[a]-R[a]) for a in range(6)]
    worst = (0, None, None)
    for g in vertices(u):
        mm = [m[a]-g[a] for a in range(6)] + list(g)
        v, pat, opt = solve(mm, E12, 5, tl=tl)
        if v is None: v = 9
        if verbose: print('  reply', [round(x, 3) for x in g], v, 'opt' if opt else '', flush=True)
        if v > worst[0]: worst = (v, g, pat)
        if stop and v > t+1e-6: break
    return worst
if __name__ == '__main__':
    t = float(sys.argv[1]); p = tuple(float(x) for x in sys.argv[2].split(','))
    R = [float(x) for x in sys.argv[3].split(',')]; tl = float(sys.argv[4]) if len(sys.argv) > 4 else 8
    assert sum(R) <= t+1e-9, sum(R)
    t0 = time.time(); w = value(p, R, t, tl, verbose=True, stop=False)
    print(p, R, 'worst', w[0], [round(x, 3) for x in w[1]], round(time.time()-t0, 1))
