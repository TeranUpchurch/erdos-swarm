# seed the static six-row library c11S.pkl at profiles near the corner (lam, dl, dl):  python seed12.py t tl secs
from g12 import *
t = Fr(sys.argv[1]); tl = float(sys.argv[2]); T0 = time.time(); b = Bd(MASS3, stat8.E6, range(3), 6, t, libS(), 'static'); n0 = len(b.pats); rng = random.Random(5); got = []; bad = []
pts = [(p, q, r) for p in (.448, .452, .456, .46, .465, .47, .476) for q in [2-float(t)-2*p-x for x in (0, .008, .018, .03)] for r in [q-x for x in (0, .01, .025)]]
rng.shuffle(pts)
for p, q, r in pts:
    if time.time()-T0 > float(sys.argv[3]): break
    m = np.array([r, q, p, 1-p-q, 1-p-r, 1-q-r]); M = m[None]; key = (p, q, r); ok = False
    while True:
        c = b.viol(M).sum(1); i = int(np.argmin(c))
        if c[i]: break
        if b.lp(i, m, key): ok = True; break
    if ok: got.append((key, 'lib')); continue
    k, pr = b.find(list(m), tl)
    if k is None: bad.append((key, pr))
    else: got.append((key, 'new'))
new = b.pats[n0:]; old = pickle.load(open('c11S.pkl', 'rb')) if os.path.exists('c11S.pkl') else []; pickle.dump(list(dict.fromkeys(new+old))[:500], open('c11S.pkl', 'wb'))
print('points', len(pts), 'ok', len(got), 'new patterns', len(new)); print('new', [g[0] for g in got if g[1] == 'new']); print('BAD', sorted(bad), round(time.time()-T0), 's')
