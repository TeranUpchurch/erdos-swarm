# Round 13 probe (heuristic): two rigid replies G (contains P1) and G' (contains P2) on the line p = 0.455, t = 0.69, d = 0.4.
# Atoms: A = P1 n G' (a), A' = rest of P1, B = P2 n G (b), B' = rest of P2, P3, Q1, Q2, C = G n G' n Q3 (c).
# Live pairs: P1 x P2 (all), A x (P3 u Q1), B x (P3 u Q2), C x P3.  4 rows.   python two13.py tl a b c
import sys
from win11 import cpd
tl = float(sys.argv[1]); a, b, c = [float(x) for x in sys.argv[2:5]]
m = [a, 0.4-a, b, 0.4-b, 0.455, 0.145, 0.145, c]
E = [(0, 2), (0, 3), (1, 2), (1, 3), (0, 4), (0, 5), (2, 4), (2, 6), (7, 4)]
for s in (4, 5):
    w, pat = cpd(m, E, range(8), 8, s, tl, 0.8, N=400, floor=0.2); print('rows', s, 'value', w, pat)
