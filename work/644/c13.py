# Round 13: certify C-cells: triples (E1,E2,G) with empty common part, |E1 n E2| = p0 (= p, the minimal window size), |E1 n G| = q >= p (close),
# |E2 n G| = r <= min(dl, d(p)) (distant).  Tests per cell: one request with the gap rule (g13.casesC) and a certified tree; else bisect.
# usage: python c13.py t secs tl maxtime minext p0,p1,q0,q1,r0,r1 req,req,...     -> appends won cells to clib_<t>.pkl (list of dicts)
from g13 import *
def load(t):
    fn = 'clib_%s.pkl' % str(t).replace('/', '_'); return fn, (pickle.load(open(fn, 'rb')) if os.path.exists(fn) else [])
def ccell(t, b):
    return fromineqs([b[0], b[2], b[4]], [b[1], b[3], b[5]], [FF(0, -1, 1, 0), FF(2-t, -2, 0, -1), FF(DL, 0, 0, -1), FF(1, -1, -1, 0), FF(1, -1, 0, -1), FF(1, 0, -1, -1)])
if __name__ == '__main__':
    a = sys.argv; t = Fr(a[1]); secs = float(a[2]); tl = float(a[3]); mt = float(a[4]); me = float(a[5]); b = [Fr(x) for x in a[6].split(',')]; ks = a[7].split(',')
    PIECE[0] = 'C'; libs = gl(); R = req7(t); fn, CL = load(t); T0 = time.time(); g = [int(x) for x in a[8].split(',')] if len(a) > 8 else [1, 1, 1]
    stack = [ccell(t, [b[0]+(b[1]-b[0])*i/g[0], b[0]+(b[1]-b[0])*(i+1)/g[0], b[2]+(b[3]-b[2])*j/g[1], b[2]+(b[3]-b[2])*(j+1)/g[1], b[4]+(b[5]-b[4])*l/g[2], b[4]+(b[5]-b[4])*(l+1)/g[2]]) for i in range(g[0]) for j in range(g[1]) for l in range(g[2])]
    if len(a) > 9: stack = stack[int(a[9])::int(a[10])]
    won = 0; bad = []; hist = {}
    while stack:
        P = stack.pop(0)
        if P is None: continue
        if time.time()-T0 > mt: bad.append(P); continue
        ext = float((P.F.max(0)-P.F.min(0)).max()); ok = None
        for k in sorted((k for k in ks if fits(R[k], P.V)), key=lambda k: -hist.get(k, 0)):
            o = gtry(t, R[k], libs, secs, tl, cell=P)
            if o is not None: ok = k; break
        print([round(float(x), 4) for x in cent(P)], 'ext %.4f' % ext, ok, round(time.time()-T0), flush=True)
        if ok:
            hist[ok] = hist.get(ok, 0)+1; won += 1; fn, CL = load(t); CL.append({'C': [tuple(c) for c in P.C], 'V': P.V, 'req': R[ok], 'name': ok, 'trees': o}); pickle.dump(CL, open(fn, 'wb'))
        elif ext > me: stack = bis(P)+stack
        else: bad.append(P)
    pickle.dump(libs[0], open('g12lib_c13_%d.pkl' % (os.getpid() % 2), 'wb'))
    print('won', won, 'NOT', len(bad), [[round(float(x), 4) for x in cent(P)] for P in bad[:12]], round(time.time()-T0), 's')
