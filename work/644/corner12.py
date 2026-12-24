# Round 12: close the last cells of piece B near q = r = d(p) by static patterns on fine cells (exact cuts along the best pattern's dual are not needed).
# usage: python corner12.py t dm minext tl maxtime part nparts
from gc12 import *
a = sys.argv; t = Fr(a[1]); dm = float(a[2]); me = float(a[3]); tl = float(a[4]); mt = float(a[5]); pt, np_ = int(a[6]), int(a[7]); T0 = time.time(); tag = 'B_%s' % str(t).replace('/', '_')
fn = 'gc12_%s_%d.pkl' % (tag, 10+pt); allr = loadres(tag); res = pickle.load(open(fn, 'rb')) if os.path.exists(fn) else {}; pre = {k[:i] for k in allr for i in range(len(k))}; known = pre | set(allr)
libs = gl(); R = req6(t); st = Bd(MASS3, stat8.E6, range(3), 6, t, libS(), 'static'); L = lins3(t, 'B'); stack = [root3(t, 'B')]; op = []
while stack:
    P = stack.pop()
    if P.path in allr or simple(P, st, L) is not None: continue
    if (P.F.max(0)-P.F.min(0)).max() <= dm and P.path not in pre: op.append(P)
    else: stack += kids(P, t, known) if (P.F.max(0)-P.F.min(0)).max() <= dm else bis(P)
op.sort(key=lambda P: [float(x) for x in cent(P)]); print('open', len(op), [[round(float(x), 3) for x in cent(P)]+[round(float((P.F.max(0)-P.F.min(0)).max()), 3)] for P in op], flush=True); stack = op[pt::np_]; won = 0; bad = []; nf = 0; dead = set()
while stack:
    P = stack.pop(0)
    if time.time()-T0 > mt: bad.append(P); continue
    r = simple(P, st, L)
    if r is not None: res[P.path] = ('simple', r); won += 1; continue
    ext = (P.F.max(0)-P.F.min(0)).max()
    if ext <= 0.007 and time.time()-T0 < mt-tl:      # a pattern for the centre, then again
        c = cent(P)
        if c not in dead:
            m = [float(x) for x in (c[2], c[1], c[0], 1-c[0]-c[1], 1-c[0]-c[2], 1-c[1]-c[2])]; M = np.array(m)[None]; cov = False
            while True:
                v = st.viol(M).sum(1); i = int(np.argmin(v))
                if v[i]: break
                if st.lp(i, M[0], c): cov = True; break
            if not cov:
                nf += 1; dead.add(c); k, pr = st.find(m, tl); r = simple(P, st, L) if k is not None else None
                if k is None: print('   no pattern at', [round(float(x), 4) for x in c], pr, flush=True)
                if r is not None: res[P.path] = ('simple', r); won += 1; continue
    if 0.003 < ext <= 0.0095:
        w = None
        for k, sc in (('TE', 25), ('D21_0_0', 15)):
            if time.time()-T0 > mt-sc: continue
            o = gtry(t, R[k], libs, sc, 4, cell=P)
            if o is not None: w = k; break
        print('  ', [round(float(x), 4) for x in cent(P)], round(float(ext), 4), w, round(time.time()-T0), flush=True)
        if w: res[P.path] = ('gap', w, R[w], o); won += 1; pickle.dump(res, open(fn, 'wb')); continue
    if ext <= me: bad.append(P)
    else: stack = kids(P, t, known)+stack
pickle.dump(res, open(fn, 'wb')); old = pickle.load(open('c11S.pkl', 'rb')); pickle.dump(list(dict.fromkeys(st.pats[-40:]+old))[:500], open('c11S.pkl', 'wb'))
pickle.dump(libs[0], open('g12lib_k%d.pkl' % pt, 'wb')); print('part', pt, 'won', won, 'finds', nf, 'NOT', len(bad), [[round(float(x), 4) for x in cent(P)]+[round(float((P.F.max(0)-P.F.min(0)).max()), 4)] for P in bad[:14]], round(time.time()-T0), 's')
