# failing states of requests at a fixed profile, with long CP-SAT values of the main board and derived triples
# python lost12.py t piece p,q,r tlong req ...
from g12 import *
import farm
a = sys.argv; t = Fr(a[1]); PIECE[0] = a[2]; prof = tuple(Fr(x) for x in a[3].split(',')); R = req6(t); libs = gl(); T0 = time.time()
for k in a[5:]:
    if not fits(R[k], [prof]): print(k, 'does not fit'); continue
    S = gsetup(t, R[k], prof)
    for lab, ex in cases(S):
        P = groot(S, ex)
        if P is None: continue
        B, lins = boards(S, t, libs); lv, lf, lo = solve(P, B, lins, 12, 2, stoplost=1, mindiam=0.004, log=False)
        if not lf: print(k, lab, 'ok', round(time.time()-T0)); continue
        if not lo: print(k, lab, 'slow', len(lv), len(lf)); continue
        v = lo[0][0]; o = []
        for b in B:
            m = [max(0., float(ev(f, v))) for f in b.forms]; w, pat, lb = farm.cps(m, b.E, list(range(6, 12)) if b.s == 5 else [3, 4, 5], b.s, float(a[4]), N=800); o.append('%s %.4f lb %.4f' % (b.name, w, lb))
            if b.s == 6: o.append(str([round(x, 3) for x in m[:3]]))
        print(k, lab, 'LOST u', [round(float(ev(f, v)), 3) for f in S['u']], 'T', [round(float(ev(f, v)), 3) for f in S['T']], o, round(time.time()-T0), flush=True); break
