# Round 10: raised light threshold dl (delta).  "Distant" = meets in <= dl; every triple with empty common part and pairs <= dl
# must be won unconditionally (part 'light').  p0 = least intersection in (dl, b].
# usage: python r10.py tnum tden dlnum dlden maxtime mindiam tl part [part ...]
import sys, pickle, os, time
from fractions import Fraction as Fr
import eng8
from eng8 import *
import stat8
from adB8 import E5
H = Fr(1, 2)
MASSM = [(0, 0, 0, 1, 0, 0), (0, 0, 1, -1, 0, 0), (0, 0, 0, 0, 1, 0), (1, -1, 0, 0, -1, 0), (0, 1, 0, 0, 0, 0), (0, 0, 0, 0, 0, 1)]
E2 = [(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 4), (2, 5), (2, 7), (5, 6)]
def mass2(t):
    return [(0, 0, 0, 0, 1, 0), (0, 0, 1, 0, -1, 0), (1-t, 0, -1, 1, 0, 0), (t-1, 0, 1, 0, 0, 0), (1, -1, 0, -1, 0, 0),
            (0, 1, 0, 0, 0, 0), (0, 0, 0, 0, 0, 1), (1, -1, -1, 0, 0, 0)]
def pieces(t, dl):
    lam = (2-t)/3; b = 1-2*t/3; qr = (0, 0, 1, -1); big = (1-t/2, -H, -1, 0); cap = (2-t, -2, -1, 0)
    return {'light': ([0, 0, 0], [dl]*3, [qr, (0, 1, -1, 0)]),
            'B': ([max(lam, dl), 0, 0], [b, dl, dl], [qr, cap]),
            'LL': ([dl, 0, 0], [lam, dl, dl], [qr]),
            'LH': ([dl, dl, 0], [lam, 1, dl], [big, (0, -1, 1, 0)]),
            'HH': ([dl, dl, dl], [lam, 1, 1], [big, (0, -1, 0, 1), qr])}
def tests(t, name, band):
    L = stat8.lintests(t)
    M1 = Lin('M1', [(t-1, 0, 1, -1), (t-1, 0, 1, 0)]); N1 = Lin('N1', [(t-1, 1, 0, -1), (-Fr(1, 20), 0, 1, 0)])
    N2 = Lin('N2', [(-Fr(1, 5), 0, 1, 0), (-PN, 1, 0, 0), (1-t, -1, 0, 1)])
    M2 = Lin('M2', [(1-t, 0, -1, 1), (t-1+band, 0, 1, -1)])
    N2L = Lin('N2', [(1-t, -1, 0, 1), (t-1+BN, 1, 0, -1), (-QN, 0, 1, 0)])
    if name == 'light': return L+[M1, N1, N2L]
    if name == 'LL': return L+[M1, N1, N2L]
    if name == 'light_old': return L+[M1, Lin('M2', [M2.forms[0], (t-1+BL, 0, 1, -1), (-QM, 0, 1, 0)])]    # extremal light triple: least median q  (M1L, M2L)
    N2b = Lin('N2b', [(Fr(12, 25), -1, 0, 0), (-Fr(3, 10), 0, 1, 0), (1-t, -1, 0, 1), (t-1+Fr(3, 50), 1, 0, -1)])
    N2c = Lin('N2c', [(Fr(12, 25), -1, 0, 0), (-Fr(47, 100), 1, 0, 0), (-Fr(1, 5), 0, 1, 0), (1-t, -1, 0, 1), (t-1+Fr(1, 50), 1, 0, -1)])
    N2d = Lin('N2d', [(-Fr(12, 25), 1, 0, 0), (-Fr(1, 5), 0, 1, 0), (1-t, -1, 0, 1), (t-1+Fr(1, 25), 1, 0, -1)])
    if name == 'B': return L+[M1, N1, N2b, N2c, N2d]+[Lin('D'+str(i), [(-a, 1, 0, 0), (b_, -1, 0, 0), (-c, 0, 1, 0), (-d, 0, 0, 1), (1-t, -1, 0, 1)]) for i, (a, b_, c, d) in enumerate(DBOX)]
    if name == 'LL': return L+[M1, N1]
    if name == 'LH': return L+[M1, M2]
    return L+[M1]
def rep(t, dl, part, band):
    lam = (2-t)/3; b = 1-2*t/3
    if part == 'M1':
        return from_ineqs([dl, 0, 0, 0, 0], [b, 1, 1, 1, 1], [(t-1, 0, 1, 0, 0, 0), (1-t/2, -H, -1, 0, 0, 0), (0, 0, 1, -1, 0, 0),
            (0, 0, -1, 0, 1, 0), (2-t, -1, -1, 0, -1, 0), (1, 0, 0, -1, -1, -1), (2-t, -2, -1, 0, 0, 0)]), MASSM, E5, [3, 5]
    if part == 'M1L':   # light triple p >= q >= r with least q: |G cap E1| < q, so |G cap E2| >= q (else a light triple with smaller median)
        return from_ineqs([1-t, 0, 0, 0, 0], [dl, 1, 1, 1, 1], [(t-1, 0, 1, 0, 0, 0), (0, 1, -1, 0, 0, 0), (0, 0, 1, -1, 0, 0),
            (0, 0, -1, 0, 1, 0), (2-t, -1, -1, 0, -1, 0), (1, 0, 0, -1, -1, -1)]), MASSM, E5, [3, 5]
    if part == 'M2L':
        return from_ineqs([QM, QM, 0, 0, 0], [dl, dl, dl, 1, 1], [(1-t, 0, -1, 1, 0, 0), (1, 0, -1, 0, -1, -1), (1, 0, -1, -1, 0, -1), (0, 1, -1, 0, 0, 0),
            (0, 0, 1, -1, 0, 0), (0, 0, 1, 0, -1, 0), (t-1+BL, 0, 1, -1, 0, 0)]), mass2(t), E2, [3, 6, 7]
    # light triple with lexicographically least (p,q): hub E1, avoid P2,Q1,pt of P3,S3 in E3\P2: |G cap E1| < p forces |G cap E3| >= p
    if part == 'N1L':   # z = (q,p,w,g,n), r <= p+t-1
        return from_ineqs([Fr(1, 20), 1-t, 0, 0, 0], [dl, dl, dl, 1, 1], [(0, -1, 1, 0, 0, 0), (0, 0, 1, -1, 0, 0), (0, 0, -1, 0, 1, 0),
            (2-t, -1, -1, 0, -1, 0), (1, 0, 0, -1, -1, -1)]), MASSM, E5, [3, 5]
    if part == 'N2L':   # z = (q,p,r,w,n), p+t-1 <= r <= p+t-1+BN, q >= QN
        return from_ineqs([QN, max(QN, 1-t), 0, 0, 0], [dl, dl, dl, dl, 1], [(1-t, 0, -1, 1, 0, 0), (1, 0, -1, 0, -1, -1), (1, 0, -1, -1, 0, -1),
            (0, -1, 1, 0, 0, 0), (0, 1, 0, -1, 0, 0), (0, 0, 1, 0, -1, 0), (t-1+BN, 0, 1, -1, 0, 0)]), mass2(t), E2, [3, 6, 7]
    if part == 'N2LL':  # piece LL: same, p >= dl, w <= dl by the gap rule
        return from_ineqs([QN, dl, 0, 0, 0], [dl, lam, dl, dl, 1], [(1-t, 0, -1, 1, 0, 0), (1, 0, -1, 0, -1, -1), (1, 0, -1, -1, 0, -1),
            (0, 1, 0, -1, 0, 0), (t-1+BN, 0, 1, -1, 0, 0)]), mass2(t), E2, [3, 6, 7]
    if part == 'N1':
        return from_ineqs([Fr(1, 20), dl, 0, 0, 0], [dl, b, dl, 1, 1], [(2-t, -1, -2, 0, 0, 0), (0, 0, 1, -1, 0, 0), (0, 0, -1, 0, 1, 0),
            (2-t, -1, -1, 0, -1, 0), (1, 0, 0, -1, -1, -1), (2-t, 0, -2, -1, 0, 0)]), MASSM, E5, [3, 5]
    base = [(1-t, 0, -1, 1, 0, 0), (1, 0, -1, 0, -1, -1), (1, 0, -1, -1, 0, -1), (1, -1, -1, 0, 0, 0), (1, -1, 0, -1, 0, 0)]
    if part == 'N2':
        return from_ineqs([Fr(1, 5), max(lam, PN, dl), 0, 0, 0], [dl, b, dl, dl, 1],
            base+[(2-t, -1, -2, 0, 0, 0), (0, 1, 0, -1, 0, 0), (2-t, 0, -2, 0, -1, 0)]), mass2(t), E2, [3, 6, 7]
    if part == 'M2':
        return from_ineqs([dl, dl, 0, 0, 0], [lam, 1, dl, 1, 1], base+[(0, -1, 1, 0, 0, 0), (1-t/2, -H, -1, 0, 0, 0), (0, 0, 1, 0, -1, 0),
            (t-1+band, 0, 1, -1, 0, 0)]), mass2(t), E2, [3, 6, 7]
import lib as LB
BN = Fr(6, 100); QN = Fr(3, 10)       # N2 in light / LL: q >= QN, p+t-1 <= r <= p+t-1+BN
PN = Fr(12, 25)
DBOX = [(Fr(23, 50), Fr(49, 100), Fr(8, 25), Fr(8, 25)), (Fr(47, 100), Fr(12, 25), Fr(1, 5), Fr(19, 100)), (Fr(9, 20), Fr(47, 100), Fr(1, 5), Fr(1, 5)), (Fr(12, 25), Fr(27, 50), Fr(1, 5), Fr(1, 5))]   # lemma D (r10b.py) certified for p in [a,b], q >= c, r >= d (both TY)
QM = Fr(37, 100); BL = Fr(7, 100)     # light: M2 used for q >= QM, q+t-1 <= r <= q+t-1+BL
class FB(Board):
    """pattern finder = lib.py local search (fast), then CP-SAT"""
    def find(b, zs, tl=1.0, **kw):
        if not hasattr(b, 'L'):
            b.L = LB.Lib(len(b.mass), b.E, b.s); b.seen = {}; b.L.rng.seed(time.time_ns())
            for p in b.lib:
                fam = tuple(sum(1 << S for S in ms) for ms in p)
                if fam not in b.L.key: b.L.key.add(fam); b.L.pats.append(fam)
            b.L.reset()
        res = None; full = b.full
        for i, z in enumerate(zs):
            key = tuple(round(float(x), 4) for x in z)
            if key in b.seen: continue
            v, bi, _ = b.L.query([max(0.0, float(x)) for x in b.m(z)], float(b.t)-0.004, tl if i == 0 else tl/3); b.seen[key] = v
            if v <= float(b.t):
                pat = b.add([minimal([S for S in range(1, full+1) if b.L.pats[bi][a] >> S & 1]) for a in range(len(b.mass))])
                if i == 0 and b.lp(pat, z)[0]: res = pat
        return res, False
def run(t, dl, part, mt, md, tl, band=Fr(1, 50), write=True):
    tag = '%d_%d_%d_%d' % (t.numerator, t.denominator, dl.numerator, dl.denominator)
    if part in ('light', 'B', 'LL', 'LH', 'HH'):
        P = from_ineqs(*pieces(t, dl)[part]); lib = 'lib10_S_%s.pkl' % part; bd = FB(stat8.MASS, stat8.E6, 6, t, [3, 4, 5], lib)
        if not bd.lib:
            for f in ('stat9_%s.pkl' % part, 'stat9_HH.pkl', 'stat9_LL.pkl', 'stat9_pts.pkl'):
                if os.path.exists(f):
                    for p in pickle.load(open(f, 'rb'))[:25]: bd.add(p)
        import glob
        for f in sorted(glob.glob('map10_lib_*.pkl')):
            for fam in pickle.load(open(f, 'rb')): bd.add([minimal([S for S in range(1, 64) if x >> S & 1]) for x in fam])
        L = tests(t, part, band)
    else:
        P, m, E, cl = rep(t, dl, part, band); lib = 'lib10_%s.pkl' % part; bd = FB(m, E, 5, t, cl, lib); L = []
        src = {'M1': 'lib9_M.pkl', 'N1': 'lib9_N1_1000.pkl', 'N2': 'lib9_N2_701_1000.pkl', 'M2': 'lib9_M2_7_10.pkl', 'M1L': 'lib10_M1.pkl', 'M2L': 'lib10_M2.pkl', 'N1L': 'lib10_M1.pkl', 'N2L': 'lib10_M2.pkl', 'N2LL': 'lib10_M2.pkl'}[part]
        if not bd.lib and os.path.exists(src):
            for p in pickle.load(open(src, 'rb'))[:40]: bd.add(p)
    leaves, left = solve(P, bd, L, mindiam=md, tl=tl, maxtime=mt)
    print(part, 't', float(t), 'dl', float(dl), 'leaves', len(leaves), 'LEFT', len(left), sorted({x if isinstance(x, str) else 'S' for _, x in leaves}), flush=True)
    for Q in sorted(left, key=diam)[::-1][:8]: print('   LEFT', [round(float(x), 4) for x in cent(Q)], 'diam', round(diam(Q), 4), flush=True)
    if write:
        pickle.dump({'name': part, 't': t, 'dl': dl, 'band': band, 'leaves': [(Q.path, x) for Q, x in leaves], 'left': [Q.path for Q in left]},
                    open('cert10_%s_%s.pkl' % (part, tag), 'wb'))
    return leaves, left
if __name__ == '__main__':
    a = sys.argv; t = Fr(int(a[1]), int(a[2])); dl = Fr(int(a[3]), int(a[4]))
    band = Fr(1, 50)
    for part in a[8:]:
        if part.startswith('band='): band = Fr(part[5:]); continue
        if part.startswith('BL='): BL = Fr(part[3:]); continue
        if part.startswith('BN='): BN = Fr(part[3:]); continue
        if part.startswith('QN='): QN = Fr(part[3:]); continue
        if part.startswith('PN='): PN = Fr(part[3:]); continue
        if part.startswith('QM='): QM = Fr(part[3:]); continue
        run(t, dl, part, float(a[5]), float(a[6]), float(a[7]), band)
