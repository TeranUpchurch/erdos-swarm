# Round 12: certificate builder for piece B with the gap-rule replies of g12.py.  Cells = open cells of stage 1 (cells11.stage1).
# usage: python gc12.py t part nparts dm secs_per_try maxtime tl ntry      output gc12_B_<t>_<part>.pkl : {cell path: ('simple', x) | ('gap', name, req, trees)}
from g12 import *
def loadres(tag):
    res = {}
    for f in glob.glob('gc12_%s_*.pkl' % tag):
        try: res.update(pickle.load(open(f, 'rb')))
        except (EOFError, pickle.UnpicklingError): pass
    return res
def kids(P, t, known):
    """children of an open cell: the halves already used in stored results, else a cut along the N1 boundary r = p+t-1, else a bisection"""
    b = bis(P)
    if any(Q.path in known for Q in b): return b
    f = FF(t-1, 1, 0, -1); v = [ev(f, x) for x in P.V]
    if max(v) > Fr(1, 500) and min(v) < -Fr(1, 500): return [Q for Q in (cut(P, f), cut(P, tuple(-x for x in f))) if Q is not None]
    return b
def main():
    a = sys.argv; t = Fr(a[1]); pt, np_ = int(a[2]), int(a[3]); dm = float(a[4]); secs = float(a[5]); mt = float(a[6]); tl = float(a[7]); ntry = int(a[8]); T0 = time.time()
    tag = 'B_%s' % str(t).replace('/', '_'); fn = 'gc12_%s_%d.pkl' % (tag, pt); L = lins3(t, 'B'); st = Bd(MASS3, stat8.E6, range(3), 6, t, libS(), 'static')
    allr = loadres(tag); res = pickle.load(open(fn, 'rb')) if os.path.exists(fn) else {}; leaves, op = stage1(t, 'B', dm); print('open', len(op), 'known', len(allr), round(time.time()-T0), 's', flush=True)
    pre = {k[:i] for k in allr for i in range(len(k))}
    known = pre | set(allr); R = req6(t); order = ['D21_0_0', 'T', 'T2', 'TE', 'D21_1_0', 'D23_0_0', 'D12_0_0', 'D13_0_0', 'E', 'T1', 'TE4', 'F2_1/2', 'F3_2/3', 'F3_1/2', 'F1_1/2', 'F2_2/3', 'D21_0_1', 'D21_1_1', 'D23_1_0', 'D21_1/2_0', 'D21_0_1/2']
    hist = []
    for k, v in allr.items():
        if v[0] == 'gap':
            c = np.mean([[float(x) for x in f] for f in v[3]['c']], 0) if 'c' in v[3] else None
            if c is not None: hist.append((c, v[1]))
    libs = gl(); stack = [P for i, P in enumerate(sorted(op, key=lambda P: [cent(P)[1]+cent(P)[2] > Fr(37, 50)]+[round(float(x), 2) for x in cent(P)])) if i % np_ == pt]; bad = []; nw = 0
    while stack:
        P = stack.pop(0)
        if P.path in allr: nw += 1; continue
        if time.time()-T0 > mt: bad.append(P); continue
        r = simple(P, st, L)
        if r is not None: res[P.path] = ('simple', r); nw += 1; continue
        ext = (P.F.max(0)-P.F.min(0)).max()
        if P.path in pre: stack = kids(P, t, known)+stack; continue
        v = [ev(FF(t-1, 1, 0, -1), x) for x in P.V]
        if max(v) > Fr(1, 500) and min(v) < -Fr(1, 500): stack = kids(P, t, known)+stack; continue
        T1 = time.time(); cc = P.F.mean(0)[1:]; near = lambda k: min([float(np.abs(c-cc).max()) for c, kk in hist if kk == k]+[0.1+0.01*order.index(k)]); tried = []; ok = None
        for k in sorted((k for k in order if fits(R[k], P.V)), key=near)[:ntry]:
            if min([float(np.abs(c-cc).max()) for c, kk in hist if kk == k]+[1]) > 0.03 and gtry(t, R[k], libs, 8, 3, prof=cent(P)) is None: tried.append((k, 'c')); continue
            inf = []; o = gtry(t, R[k], libs, secs, tl, cell=P, info=inf)
            if o is not None: ok = k; break
            tried.append((k,)+inf[0][:4])
        if ok: trees = {x: y for x, y in o.items()}; res[P.path] = ('gap', ok, R[ok], trees); hist.append((cc, ok)); nw += 1; pickle.dump(res, open(fn, 'wb')); pickle.dump(libs[0], open('g12lib_c%d.pkl' % pt, 'wb'))
        elif ext > 0.006: stack = kids(P, t, known)+stack
        else: bad.append(P)
        pickle.dump(libs[0], open('g12lib_c%d.pkl' % pt, 'wb'))
        print([round(float(x), 3) for x in cent(P)], 'ext %.3f' % ext, 'WON '+ok if ok else 'split', tried, round(time.time()-T1), 's todo', len(stack), flush=True)
    pickle.dump(res, open(fn, 'wb')); print('part', pt, 'won', nw, 'NOT', len(bad), [[round(float(x), 3) for x in cent(P)] for P in bad[:15]], round(time.time()-T0), 's')
if __name__ == '__main__': main()
