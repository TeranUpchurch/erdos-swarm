# Round 10: certifier with several boards per state: main 5-row board of E1,E2,E3,G plus 6-row static boards of derived triples (Ei,Ej,G)
# (allowed when G avoids Ei cap Ej).  Every state must pass ONE test at all vertices of its cell.
# usage: python r10b.py tnum tden dlnum dlden maxtime mindiam tl lemma [KEY=val ...] ...
import sys, pickle, os, time, glob
from fractions import Fraction as Fr
from eng8 import *
import stat8, r10
from r10 import FB
H = Fr(1, 2)
class X(tuple):      # affine form
    def __add__(a, b): b = X.c(b, len(a)); return X(x+y for x, y in zip(a, b))
    __radd__ = __add__
    def __neg__(a): return X(-x for x in a)
    def __sub__(a, b): return a+(-X.c(b, len(a)))
    def __rsub__(a, b): return (-a)+b
    def __mul__(a, k): return X(x*Fr(k) for x in a)
    __rmul__ = __mul__
    @staticmethod
    def c(b, n): return b if isinstance(b, X) else X([Fr(b)]+[Fr(0)]*(n-1))
def vars_(n): return [X([Fr(0)]+[Fr(int(i == j)) for j in range(n)]) for i in range(n)]
class CB(FB):
    """finder: quick library/local search, then CP-SAT minimising the max load (usually optimal in seconds)"""
    stats = [0, 0.0]
    def find(b, zs, tl=1.0, **kw):
        from farm import cps
        if not hasattr(b, 'seenc'): b.seenc = set()
        z = zs[0]; key = tuple(round(float(x), 4) for x in z)
        if key in b.seenc: return None, False
        b.seenc.add(key); m = [max(0., float(v)) for v in b.m(z)]; T = time.time()
        w, pat, lb = cps(m, b.E, b.closers, b.s, tl); CB.stats[0] += 1; CB.stats[1] += time.time()-T; CB.stats.append((round(w, 3), round(lb, 3)))
        if pat is None or w > float(b.t)+0.004: return None, False
        pat = b.add(pat); return (pat, False) if b.lp(pat, z)[0] else (None, False)
class Multi:
    def __init__(s, boards, name):
        s.B = boards; s.lib = []; s.name = name; s.fn = 'libm_%s.pkl' % name; s.t = boards[0].t
        if os.path.exists(s.fn):
            for i, p in pickle.load(open(s.fn, 'rb')):
                if i < len(boards): boards[i].add(p)
        s.used = set(); s.sync(); s.used = set()
        for b in boards: b.margin = 0.004
    def sync(s):
        have = set(s.lib)
        for i, b in enumerate(s.B):
            for p in b.lib:
                if (i, p) not in have: s.lib.insert(0, (i, p)); s.used.add((i, p))
    @property
    def nlp(s): return sum(b.nlp for b in s.B)
    def lp(s, ip, z): return s.B[ip[0]].lp(ip[1], z)
    def cutform(s, ip, lam, c=None): return s.B[ip[0]].cutform(ip[1], lam, c)
    def find(s, zs, tl=1.0, **kw):
        res = None
        for i, b in enumerate(s.B):
            p, _ = b.find(zs, tl=tl)
            if p is not None and res is None: res = (i, p)
        s.sync(); return res, False
    def save(s):
        old = pickle.load(open(s.fn, 'rb')) if os.path.exists(s.fn) else []
        used = [x for x in s.lib if x in s.used]; pickle.dump(list(dict.fromkeys(used+old))[:300], open(s.fn, 'wb'))
def static_board(t, x, y, z, one, lib6):       # x,y,z = pair intersections of a triple (z=|AB|,y=|AC|,x=|BC|)
    b = FB([x, y, z, one-z-y, one-z-x, one-y-x], stat8.E6, 6, t, [3, 4, 5], None)
    for p in lib6: b.add(p)
    return b
def lib6():
    out = []
    for f in sorted(glob.glob('map10_lib_*.pkl')):
        for fam in pickle.load(open(f, 'rb')): out.append([minimal([S for S in range(1, 64) if x >> S & 1]) for x in fam])
    for f in ['lib10_S_%s.pkl' % n for n in ('B', 'light', 'LL', 'LH')]:
        if os.path.exists(f): out += pickle.load(open(f, 'rb'))[:12]
    return out
def lintests(t, tr, one):    # K1/K2 on a derived triple
    out = []
    for i in range(3):
        x = tr[i]; s = tr[(i+1) % 3]+tr[(i+2) % 3]
        out.append(Lin('K1', [t*one-x-s, (3*t-1)*one-2*x, (3*t-1)*one-3*s]))
        out.append(Lin('K2', [x+s-t*one, t*one-s, (3*t-1)*one-2*x, (7*t-2)*one-4*x-3*s, (4*t-1)*one-2*x-3*s]))
    return out
OPT = {}
def spec(name, t, dl):
    lam = (2-t)/3; bb = 1-2*t/3; o = lambda k, d: Fr(OPT.get(k, d)); L6 = lib6(); one = None
    if name in ('N2', 'N2L', 'N2LL'):  # avoid P2,Q1,pt P3,S3 in P1.   z = (q,p,r,w,n,T3)
        q, p, r, w, n, T = v = vars_(6); one = X.c(1, 7); k = r-(t+p-1)
        lo = [o('QL', '1/5'), o('PL', '0'), o('RL', '0'), 0, 0, 0]; hi = [dl, o('PH', '1'), dl, dl, 1, 1]
        c = [k, 1-q-p-0*q, 1-q-r, 1-w-n-T, T-p, 2-t-q-p-T, 1-p-r-n, q-r, o('RH', '1')-r, o('BN', '1')-k]
        if name == 'N2': lo[1] = max(lam, dl, lo[1]); hi[1] = min(bb, hi[1]); c += [2-t-2*p-q, 2-t-2*p-w]
        if name == 'N2LL': lo[1] = dl; hi[1] = lam
        if name == 'N2L': lo[1] = max(1-t, lo[1]); hi[1] = dl; c += [p-q, p-w]
        P = from_ineqs(lo, hi, c); main = CB([w, p-w, k, one*(t-1)+p, 1-q-r, q, n, 1-q-p], r10.E2, 5, t, [3, 6, 7], None)
        for f in ('lib10_N2.pkl', 'lib10_N2L.pkl', 'lib10_N2LL.pkl', 'lib10_M2.pkl'):
            if os.path.exists(f):
                for x in pickle.load(open(f, 'rb')): main.add(x)
        return P, [main, static_board(t, T, q, w, one, L6)], lintests(t, [T, q, w], one)
    if name == 'D':    # piece B.  avoid P2, U3 of P3 (1-q-p, plus a point), S3 in P1 (t+p-1).  z = (q,p,r,w,k,g1,g2,g3)
        q, p, r, w, k, g1, g2, g3 = vars_(8); one = X.c(1, 9)
        lo = [o('QL', '1/5'), max(lam, dl, o('PL', '0')), o('RL', '0')]+[0]*5; hi = [dl, min(bb, o('PH', '1')), dl]+[1]*5
        c = [2-t-2*p-q, q-r, 1-p-q-g1, 1-p-r-g2, 1-q-r-g3, 2*p+q-1-w, r-(t+p-1)-k, 1-w-k-g1-g2-g3, 2-t-2*p-w-g1, k+g3-p, o('RH', '1')-r]
        ty = OPT.get('TY', 'c')
        c += [w+k+g2-p] if ty == 'c' else [2-t-2*p-w-k-g2]
        P = from_ineqs(lo, hi, c)
        # atoms 0 W,1 P3-W,2 K,3 P1-K,4 P2,5 G1,6 Q1-G1,7 G2,8 G3,9 Q3-G3
        E = [(0, 2), (0, 3), (1, 2), (2, 4), (0, 4), (0, 8), (0, 9), (1, 8), (2, 5), (2, 6), (3, 5), (4, 7)]
        main = CB([w, p-w, k, r-k, q, g1, 1-p-q-g1, g2, g3, 1-q-r-g3], E, 5, t, [6, 7, 9], None)
        return P, [main, static_board(t, k+g3, q, w+g1, one, L6)], lintests(t, [k+g3, q, w+g1], one)
def run(name, t, dl, mt, md, tl, key=''):
    P, B, lins = spec(name, t, dl)
    if P is None: print(name, 'EMPTY polytope'); return [], []
    print(name, 't', float(t), OPT, len(P.V), 'vertices', flush=True)
    M = Multi(B, name+OPT.get('TY', '')); leaves, left = solve(P, M, lins, mindiam=md, tl=tl, maxtime=mt)
    print(name, 'leaves', len(leaves), 'LEFT', len(left), 'types', [x if isinstance(x, str) else 'SD'[x[0]] if x[0] else 'R' for _, x in leaves], flush=True)
    print('   cpsat', CB.stats[0], round(CB.stats[1], 1), 's', CB.stats[2:][-25:])
    for Q in sorted(left, key=diam)[::-1][:8]: print('   LEFT', [round(float(x), 4) for x in cent(Q)], 'diam', round(diam(Q), 4), len(Q.V), flush=True)
    pickle.dump({'name': name, 't': t, 'dl': dl, 'opt': dict(OPT), 'leaves': [(Q.path, x) for Q, x in leaves], 'left': [Q.path for Q in left]},
                open('certm_%s%s_%d_%d.pkl' % (name, key, t.numerator, t.denominator), 'wb'))
    return leaves, left
if __name__ == '__main__':
    a = sys.argv; t = Fr(int(a[1]), int(a[2])); dl = Fr(int(a[3]), int(a[4]))
    for x in a[8:]:
        if '=' in x: k, v = x.split('='); OPT[k] = v
        else: run(x, t, dl, float(a[5]), float(a[6]), float(a[7]), OPT.get('KEY', ''))
