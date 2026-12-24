# Round 7: best 5-row layouts (CP-SAT, any layout) for the K2 request, reduced atoms, worst over a grid of maximal replies.
# Atoms: W (w), P1' (x-w), G1 (g1), Phi = Q1\G1 (1-s-g1), P23 (s), G23 (g23). P2,P3 and G2,G3 merged (over-approximation).
# usage: python k2red.py t x s n
import sys
import ex4
t, x, s, n = float(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4])
E = [(0, 4), (0, 3), (0, 2), (1, 2), (4, 5)]
wmax = max(0.0, x+s-t); worst = (0, None)
for i in range(n+1):
    w = wmax*i/n
    for j in range(n+1):
        g1 = (1-s)*j/n
        if w+g1 > 1: continue
        g23 = min(1-w-g1, 2-2*x-s)
        m = [w, x-w, g1, 1-s-g1, s, g23]
        v = ex4.solve(m, E, 5, N=600, tl=2.0, target=t+0.05)[0]
        v = 9 if v is None else v
        if v > worst[0]: worst = (v, (round(w, 3), round(g1, 3), round(g23, 3)))
print('t', t, 'x', x, 's', s, 'worst', worst)
