# Round 12: piece B, reply certificates with the GAP RULE for arbitrary requests.
# Request = (A, F): G avoids A_i points of atom i (atoms P1,P2,P3,Q1,Q2,Q3; A affine in the profile (1,p,q,r), sum A = t) and, for every i in F,
# one more point, so that |G n E_i| <= p-1 (allowed when the part of E_i left by A has exactly p points): then E_i is distant from G.
# u_i = |G n P_i|, g_i = |G n Q_i|, T_i = |G n E_i| = u_j+u_l+g_i.
# Gap (Theorem L4 chain): every T_i is <= min(dl, d(p)) ("d") or >= p ("c").  Light rule (Lemma A): if G misses P_i, the triple (E_j,E_l,G)
# has empty common part; for i = 1, 2 its pair P_i is distant, so T_j, T_l are not both "d".  If G misses P_3: max(T_1,T_2) >= q (extremality).
# Boards: main (12 atoms, 5 rows); derived triples (static 6 rows, K1+/K2+) for every i with P_i fully avoided.
import itertools
from cells11 import *
FF = lambda *x: tuple(Fr(y) for y in x)
M6 = [FF(0, 0, 0, 1), FF(0, 0, 1, 0), FF(0, 1, 0, 0), FF(1, -1, -1, 0), FF(1, -1, 0, -1), FF(1, 0, -1, -1)]     # |P1|,|P2|,|P3|,|Q1|,|Q2|,|Q3|
Z4 = FF(0, 0, 0, 0)
OTH = [(1, 2), (0, 2), (0, 1)]
def lin(*z): return tuple(sum(Fr(c)*f[i] for c, f in z) for i in range(4))
def req6(t):
    """name -> (six forms, forced set)"""
    out = {k: (tuple(tuple(f) for f in A)+(Z4,)*3, ()) for k, A in requests(t).items() if k != 'D'}; one = FF(1, 0, 0, 0)
    for i in (1, 0):                   # P_i fully avoided, pair (E_j,E_l)
        for h, o in (OTH[i], OTH[i][::-1]):     # E_h forced distant; E_o the other one
            # atoms of E_h: P_i, P_o, Q_h ; atoms of E_o: P_i, P_h, Q_o
            for mu in (0, Fr(1, 2), 1):
                for nu in (0, Fr(1, 2), 1):
                    A = [Z4]*6; x = lin((1, one), (-1, M6[2]), (-1, M6[i])); y = lin((t-1, one), (1, M6[2])); A[i] = M6[i]     # x = 1-p-|P_i|, y = t-1+p
                    A[o] = lin((1-mu, x)); A[3+h] = lin((mu, x)); A[h] = lin((1-nu, y)); A[3+o] = lin((nu, y))
                    out['D%d%d_%s_%s' % (i+1, h+1, mu, nu)] = (tuple(A), (h,))
    return out
def gsetup(t, req, prof=None):
    A, F = req; act = [i for i in range(6) if A[i] != M6[i]]
    nm = (['p', 'q', 'r'] if prof is None else [])+['a%d' % i for i in act]; f = aff(nm); n = len(nm)
    if prof is None: up = lambda c: tuple(Fr(x) for x in c)+(Fr(0),)*(n-3)
    else: up = lambda c: f(ev(tuple(Fr(x) for x in c), prof))
    one = f(1); mass = [up(c) for c in M6]; u = [f(**{'a%d' % i: 1}) if i in act else f() for i in range(6)]
    T = [add(u[OTH[i][0]], u[OTH[i][1]], u[3+i]) for i in range(3)]
    cs = [mass[i] for i in (3, 4, 5)]+[sub(sub(mass[i], up(A[i])), u[i]) for i in act]+[sub(one, add(*u))]
    return dict(n=n, act=act, full=[i for i in range(3) if i not in act], F=F, cs=cs, u=u, T=T, m=mass, p=mass[2], q=mass[1], d=up((2-t, -2, 0, 0)), dl=f(DL), one=one, up=up)
PIECE = ['B']; LIGHT = {'B': (0, 1), 'LL': (0, 1), 'LH': (0,), 'HH': (), 'U': ()}      # i with the pair P_i distant (light rule)
ULIB = []       # certified unconditional boxes: dicts {box: forms in the sizes (x,y,z), ...}; a triple with empty common part and sizes in a box is won
def loadU(t):
    fn = 'ulib_%s.pkl' % str(t).replace('/', '_'); ULIB[:] = pickle.load(open(fn, 'rb')) if os.path.exists(fn) else []; return fn
def ulins(x, y, z, tag):
    out = []; s = (x, y, z); N = range(len(x))
    for j, U in enumerate(ULIB):
        for pi in itertools.permutations(range(3)):
            out.append(('U%d:%d%d%d%s' % ((j,)+pi+(tag,)), [tuple(f[0]*(1 if c == 0 else 0)+sum(f[1+k]*s[pi[k]][c] for k in range(3)) for c in N) for f in U['box']]))
    return out
def cases(S):
    """list of (label, extra constraints)"""
    if PIECE[0] == 'U': return [('', [])]          # unconditional: only |G| <= 1
    out = []; T, p, d, dl, q = S['T'], S['p'], S['d'], S['dl'], S['q']
    for lab in itertools.product('cd', repeat=3):
        if any(lab[i] == 'c' for i in S['F']): continue
        if any(all(lab[j] == 'd' for j in OTH[i]) for i in S['full'] if i in LIGHT[PIECE[0]]): continue
        cs = []
        for i in range(3): cs += [sub(T[i], p)] if lab[i] == 'c' else [sub(d, T[i]), sub(dl, T[i])]
        if 2 in S['full'] and lab[0] == lab[1] == 'd':
            for i in (0, 1): out.append((''.join(lab)+'%d' % (i+1), cs+[sub(T[i], q)]))
        else: out.append((''.join(lab), cs))
    return out
def boards(S, t, libs):
    u, m = S['u'], S['m']; forms = u[:3]+[sub(m[i], u[i]) for i in range(3)]+u[3:]+[sub(m[i], u[i]) for i in (3, 4, 5)]; n = S['n']; one = S['one']
    B = [Bd(forms, E12, range(6), 5, t, libs[0], 'main')]; lins = []
    for i in S['full']:
        j, l = OTH[i]; x, y, z = m[i], S['T'][j], S['T'][l]          # pair sizes: E_j E_l, E_j G, E_l G
        B.append(Bd([x, y, z, sub(sub(one, y), z), sub(sub(one, x), z), sub(sub(one, x), y)], stat8.E6, range(3), 6, t, libs[1], 'der%d' % (i+1)))
        for L in map11.Kforms(t): lins.append((L.name+'@%d' % (i+1), [tuple(f[0]*(1 if c == 0 else 0)+f[1]*x[c]+f[2]*y[c]+f[3]*z[c] for c in range(n+1)) for f in L.forms]))
        lins += ulins(x, y, z, '@%d' % (i+1))
    return B, lins
def groot(S, extra, cell=None):
    n = S['n']; lo = [Fr(0)]*n; hi = [Fr(1)]*n; cs = list(S['cs'])+list(extra)
    if cell is not None:
        for i in range(3): lo[i] = min(v[i] for v in cell.V); hi[i] = max(v[i] for v in cell.V)
        cs = [S['up'](c) for c in cell.C]+cs
    R = fromineqs(lo, hi, cs)
    if R is None and extra:      # fromineqs drops lower-dimensional faces: certify a slightly larger polytope instead
        R = fromineqs(lo, hi, [tuple(c) for c in cs[:len(cs)-len(extra)]]+[(c[0]+Fr(1, 1000),)+tuple(c[1:]) for c in extra])
    return R
def gtry(t, req, libs, secs, tl, prof=None, cell=None, stoplost=1, md=0.002, info=None, first=None):
    """certified trees {case: leaves}, or None at the first failing case"""
    S = gsetup(t, req, prof); out = {}; T0 = time.time(); C = cases(S)
    if first: C.sort(key=lambda x: x[0] != first)
    for lab, ex in C:
        R = groot(S, ex, cell)
        if R is None: out[lab] = None; continue
        B, lins = boards(S, t, libs); lv, lf, lo = solve(R, B, lins, max(1, secs-(time.time()-T0)), tl, stoplost=stoplost, mindiam=md, log=False)
        for b in B:
            L = libs[0 if b.s == 5 else 1]; us = sorted(b.used, key=lambda i: -b.used[i]); L[:] = list(dict.fromkeys([b.pats[i] for i in us]+L+b.pats))[:300]
        if lf:
            if info is not None: info.append((lab, len(R.V), len(lv), len(lf), [([round(float(x), 3) for x in v], pr) for v, pr in lo]))
            return None
        out[lab] = [(Q.path, x) for Q, x in lv]
    return out
def fits(req, V): return all(0 <= ev(req[0][i], v) <= ev(M6[i], v) for i in range(6) for v in V)
def gl():
    m = []
    for f in sorted(glob.glob('g12lib_*.pkl')): m += pickle.load(open(f, 'rb'))[:150]
    return [list(dict.fromkeys(m+lib12(150)))[:300], libS()]
if __name__ == '__main__':       # point map: python g12.py [RQ=..] [ALL=1] [V=1] t secs tl p,q,r ...   (which request wins, at the fixed profile)
    a = sys.argv; O = dict(x.split('=') for x in a if '=' in x); a = [x for x in a if '=' not in x]; t = Fr(a[1]); secs = float(a[2]); tl = float(a[3]); libs = gl(); PIECE[0] = O.get('PC', 'B'); R = req6(t); T0 = time.time()
    ks = O['RQ'].split(',') if 'RQ' in O else ['T', 'D21_0_0', 'T2', 'TE', 'D21_1_0', 'D23_0_0', 'D12_0_0', 'D13_0_0', 'E', 'T1', 'TE4']+[k for k in R if k[0] == 'D' and '1/2' not in k]
    for z in a[4:]:
        prof = tuple(Fr(x) for x in z.split(',')); r = []; ok = []
        if time.time()-T0 > 80: print('STOP before', z); break
        T1 = time.time(); done = set()
        for k in ks:
            if k in done or not fits(R[k], [prof]) or time.time()-T1 > float(O.get('PT', 40)): continue
            inf = []; done.add(k); T2 = time.time(); o = gtry(t, R[k], libs, secs, tl, prof=prof, info=inf)
            if o is not None:
                ok.append((k, round(time.time()-T2, 1)))
                if 'ALL' not in O: break
            else: r.append((k,)+inf[0][:4]+((inf[0][4],) if 'V' in O else ()))
        print(z, 'WIN' if ok else 'LOST', ok, r if not ok else [x[0] for x in r], round(time.time()-T0), 's', flush=True)
    pickle.dump(libs[0], open('g12lib_%d.pkl' % os.getpid(), 'wb'))
