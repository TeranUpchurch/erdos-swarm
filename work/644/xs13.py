# try all X requests (and a few others) at C points, print winners.  python xs13.py t secs SC maxtime p,q,r ...
from g13 import *
a = sys.argv; t = Fr(a[1]); secs = float(a[2]); SUMC[0] = Fr(a[3]) if a[3] != 'none' else None; mt = float(a[4]); PIECE[0] = 'C'; libs = gl(); R = req7(t); T0 = time.time()
for z in a[5:]:
    prof = tuple(Fr(x) for x in z.split(',')); w = []; ls = []
    for k in [k for k in R if k[0] == 'X']+['T2', 'TE', 'TE4']:
        if time.time()-T0 > mt: break
        if not fits(R[k], [prof]): continue
        inf = []; o = gtry(t, R[k], libs, secs, 2, prof=prof, info=inf)
        if o is not None: w.append(k)
        else: ls.append((k, inf[0][0]))
    print(z, 'WINS', w, 'lost', len(ls), ls[:8], round(time.time()-T0), flush=True)
