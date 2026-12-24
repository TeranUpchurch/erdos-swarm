# try requests on one profile box of a piece:  python cell12.py t piece secs tl a,b,ql,qh,rl,rh req req ...   (per case report)
from g12 import *
a = sys.argv; t = Fr(a[1]); PIECE[0] = a[2]; secs = float(a[3]); tl = float(a[4]); b = [Fr(x) for x in a[5].split(',')]; R = req6(t); libs = gl(); loadU(t)
cs = {'B': [FF(2-t, -2, -1, 0), FF(0, 0, 1, -1)], 'LL': [FF(0, 0, 1, -1)], 'LH': [FF(0, -1, 1, 0), FF(1-t/2, -Fr(1, 2), -1, 0)], 'HH': [FF(0, -1, 0, 1), FF(0, 0, 1, -1), FF(1-t/2, -Fr(1, 2), -1, 0)], 'U': []}[a[2]]
P = fromineqs([b[0], b[2], b[4]], [b[1], b[3], b[5]], cs+[FF(1, -1, -1, 0)]); print('ulib', len(ULIB), 'vertices', len(P.V))
for k in a[6:]:
    if not fits(R[k], P.V): print(k, 'does not fit'); continue
    S = gsetup(t, R[k]); T0 = time.time(); ok = True
    for lab, ex in cases(S):
        Q = groot(S, ex, P)
        if Q is None: print('  ', k, lab, 'empty'); continue
        B, lins = boards(S, t, libs); T1 = time.time(); lv, lf, lo = solve(Q, B, lins, secs, tl, stoplost=3, mindiam=0.002, log=False)
        from collections import Counter
        print('  ', k, lab, 'verts', len(Q.V), 'leaves', len(lv), 'left', len(lf), dict(Counter(x.split(':')[0] if isinstance(x, str) else B[x[0]].name for _, x in lv)), [([round(float(x), 3) for x in v], pr) for v, pr in lo][:3], round(time.time()-T1), 's', flush=True)
        for bb in B:
            L = libs[0 if bb.s == 5 else 1]; us = sorted(bb.used, key=lambda i: -bb.used[i]); L[:] = list(dict.fromkeys([bb.pats[i] for i in us]+L+bb.pats))[:300]
        if lf: ok = False; break
    print(k, 'WON' if ok else 'LOST', round(time.time()-T0), 's', flush=True)
pickle.dump(libs[0], open('g12lib_e%d.pkl' % (os.getpid() % 2), 'wb'))
