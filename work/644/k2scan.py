# scan (x,s) for the K2 request with optimal reduced layouts. usage: python k2scan.py t n
import sys, os
os.environ['OPENBLAS_NUM_THREADS'] = '1'; os.environ['OMP_NUM_THREADS'] = '1'
import ex4
t, n = float(sys.argv[1]), int(sys.argv[2])
E = [(0, 4), (0, 3), (0, 2), (1, 2), (4, 5)]
def worst(x, s):
    wmax = max(0.0, x+s-t); wv = (0, None)
    for i in range(n+1):
        w = wmax*i/n
        for j in range(n+1):
            g1 = (1-s)*j/n
            if w+g1 > 1: continue
            g23 = min(1-w-g1, 2-2*x-s)
            m = [w, x-w, g1, 1-s-g1, s, g23]
            v = ex4.solve(m, E, 5, N=600, tl=1.0, target=t+0.05)[0]
            v = 9 if v is None else v
            if v > wv[0]: wv = (v, (round(w, 3), round(g1, 3), round(g23, 3)))
            if v > t+1e-9: return wv
    return wv
for x in [0.36, 0.40, 0.43, 0.46, 0.50, 0.527, 0.55]:
    row = []
    for s in [0.2, 0.3, 0.35, 0.4, 0.45, 0.5, 0.55, 0.6]:
        if s > t or x+s < t: row.append('  -  '); continue
        v, g = worst(x, s); row.append('%.3f' % v)
    print('x=%.3f' % x, ' '.join(row), flush=True)
