# Round 13: long CP-SAT on one reply state.  python val13.py tl t req p,q,r state(comma, the 'act' amounts) ...   prints best 5-row main value and best static value of derived triples
from g13 import *
a = sys.argv; tl = float(a[1]); t = Fr(a[2]); req = req7(t)[a[3]]; prof = tuple(Fr(x) for x in a[4].split(',')); S = gsetup(t, req, prof); B, lins = boards(S, t, [[], []])
for s in a[5:]:
    v = tuple(Fr(x) for x in s.split(',')); print('state', [float(x) for x in v], 'T', [round(float(ev(f, v)), 3) for f in S['T']], 'sum', round(float(sum(v)), 3))
    for b in B:
        T0 = time.time(); m = [max(0.0, float(ev(f, v))) for f in b.forms]; w, pat = cpd(m, b.E, b.hub, b.n, b.s, tl, 0.76, N=600, floor=0.1); print('  ', b.name, [round(x, 3) for x in m], 'value', w, round(time.time()-T0), 's', flush=True)
