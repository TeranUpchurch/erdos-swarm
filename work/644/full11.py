# Round 11: unconditional requests "one full double + split of the rest over the other two doubles" (derived static/K+ boards allowed), decision at points.
# usage: python full11.py t cp secs mode p,q,r ...      mode u (no structure) | s (gap rule, light, extremality with dl = 0.42)
import sys
from umap11 import *
import win11
def fams(t, prof):
    P = sizes(*prof); out = {}
    for L in (2, 1, 0):
        o = [i for i in range(3) if i != L]
        for f in (Fr(1, 2), Fr(1, 3), Fr(2, 3)):
            a = [Fr(0)]*6; a[L] = P[L]; rest = t-P[L]; a[o[0]] = min(rest*f, P[o[0]]); a[o[1]] = min(rest-a[o[0]], P[o[1]]); a[o[0]] = min(P[o[0]], rest-a[o[1]])
            if sum(a) == t: out['F%d_%d' % (L+1, 6*f)] = tuple(a)
    return out
if __name__ == '__main__':
    a = sys.argv; t = Fr(a[1]); e = Ev11(t, Fr(21, 50)); win11.named11 = fams
    for z in a[5:]: win11.decide(e, tuple(F(x) for x in z.split(',')), ['all'], float(a[3]), float(a[2]), random.Random(1), casef=casesU if a[4] == 'u' else cases10)
