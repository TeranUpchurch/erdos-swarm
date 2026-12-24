# Round 12: UNCONDITIONAL wins (no gap rule, no extremality, no light rule) at points x>=y>=z: K+, static, or one reply (only |G|<=1).
# usage: python u12.py t secs maxtime reqs x,y,z ...    or  python u12.py t secs maxtime reqs GRID x0:x1:n y0:y1:n z0:z1:n     results: u12_<t>_<pid>.pkl
from g12 import *
PIECE[0] = 'U'
def load(t):
    W = {}
    for f in glob.glob('u12_%s_*.pkl' % str(t).replace('/', '_')): W.update(pickle.load(open(f, 'rb')))
    return W
def static(st, prof, t, tl, K):
    for L in K:
        if all(ev(f, prof) >= 0 for f in L.forms): return L.name
    p, q, r = [float(x) for x in prof]; m = np.array([r, q, p, 1-p-q, 1-p-r, 1-q-r]); M = m[None]
    while True:
        c = st.viol(M).sum(1); i = int(np.argmin(c))
        if c[i]: break
        if st.lp(i, m, prof): return 'S'
    if tl:
        k, pr = st.find(list(m), tl)
        if k is not None: return 'S'
    return None
if __name__ == '__main__':
    a = sys.argv; t = Fr(a[1]); secs = float(a[2]); mt = float(a[3]); R = req6(t); ks = a[4].split(','); T0 = time.time(); W = load(t); mine = {}; libs = gl(); K = map11.Kforms(t)
    if a[5] == 'GRID':
        ax = [[Fr(s.split(':')[0])+(Fr(s.split(':')[1])-Fr(s.split(':')[0]))*i/max(1, int(s.split(':')[2])-1) for i in range(int(s.split(':')[2]))] for s in a[6:9]]; pts = [z for z in itertools.product(*ax) if z[0] >= z[1] >= z[2] and z[0]+z[1] <= 1]
        if len(a) > 10: pts = pts[int(a[9])::int(a[10])]
    else: pts = [tuple(sorted((Fr(x) for x in s.split(',')), reverse=True)) for s in a[5:]]
    st = Bd(MASS3, stat8.E6, range(3), 6, t, libS(), 'static'); n = 0
    for z in pts:
        if W.get(z, 'LOST') != 'LOST': continue
        if time.time()-T0 > mt: print('TIME, not done', len(pts)-n); break
        n += 1; w = static(st, z, t, 2, K); tr = []
        if w is None:
            for k in ks:
                if k in R and fits(R[k], [z]):
                    inf = []
                    if gtry(t, R[k], libs, secs, 2, prof=z, info=inf) is not None: w = k; break
                    tr.append((k, inf[0][2], inf[0][3]))
        mine[z] = w or 'LOST'; W[z] = mine[z]
    pickle.dump(mine, open('u12_%s_%d.pkl' % (str(t).replace('/', '_'), os.getpid()), 'wb')); pickle.dump(libs[0], open('g12lib_u%d.pkl' % (os.getpid() % 2), 'wb'))
    old = pickle.load(open('c11S.pkl', 'rb')); pickle.dump(list(dict.fromkeys(old+st.pats))[:500], open('c11S.pkl', 'wb'))
    for x in sorted({z[0] for z in pts}):
        print('x', round(float(x), 3)); Z = sorted({z[2] for z in pts}); print('   y\\z', ' '.join('%6.3f' % float(z) for z in Z))
        for y in sorted({z[1] for z in pts if z[0] == x}): print('  %.3f' % float(y), ' '.join('%6s' % W.get((x, y, z), '' if z > y else '?')[:6] for z in Z))
    print(round(time.time()-T0), 's')
