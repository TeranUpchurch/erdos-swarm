# Round 11: point map of the profile pieces: lin tests with K1+/K2+ (research r11), M1, N1; else static six rows (library, then CP-SAT).
# usage: python map11.py t dl step tl pieces...        HEURISTIC (grid points; static values are upper bounds)
import sys, time, pickle, os, glob
from fractions import Fraction as Fr
import r10, r10b, r10c, stat8
from eng8 import *
def Kforms(t):
    e = {'p': (0, 1, 0, 0), 'q': (0, 0, 1, 0), 'r': (0, 0, 0, 1)}
    F = lambda c0, cx, cs, x: tuple(Fr(c0 if i == 0 else 0)+cx*e[x][i]+cs*sum(e[y][i] for y in 'pqr' if y != x) for i in range(4))
    out = []
    for x in 'pqr':
        out.append(Lin('K1'+x, [F(t, -1, -1, x), F(15*t-5, -9, -2, x), F(6*t-2, -3, -2, x), F(3*t-1, 0, -3, x)]))
        out.append(Lin('K2'+x, [F(-t, 1, 1, x), F(t, 0, -1, x), F(16*t-5, -10, -3, x), F(7*t-2, -4, -3, x), F(4*t-1, -2, -3, x)]))
    return out
def Kderived(t, tr, one):
    out = []
    for i in range(3):
        x = tr[i]; s = tr[(i+1) % 3]+tr[(i+2) % 3]
        out.append(Lin('K1', [t*one-x-s, (15*t-5)*one-9*x-2*s, (6*t-2)*one-3*x-2*s, (3*t-1)*one-3*s]))
        out.append(Lin('K2', [x+s-t*one, t*one-s, (16*t-5)*one-10*x-3*s, (7*t-2)*one-4*x-3*s, (4*t-1)*one-2*x-3*s]))
    return out
def patch():
    stat8.lintests = Kforms; r10b.lintests = Kderived; r10c.lintests = Kderived
patch()
LIBF = 'lib11_static.pkl'
def loadlib(b):
    for f in [LIBF]+sorted(glob.glob('lib10_S_*.pkl')):
        if os.path.exists(f):
            for p in pickle.load(open(f, 'rb')): b.add(p)
    for p in r10b.lib6(): b.add(p)
def main():
    t = Fr(sys.argv[1]); dl = Fr(sys.argv[2]); st = Fr(sys.argv[3]); tl = float(sys.argv[4])
    b = Board(stat8.MASS, stat8.E6, 6, t, [3, 4, 5], None); loadlib(b); good = []
    print('t', float(t), 'lib', len(b.lib), flush=True); T0 = time.time()
    for name in sys.argv[5:]:
        lo, hi, cs = r10.pieces(t, dl)[name]; P = from_ineqs(lo, hi, cs); L = r10.tests(t, name, Fr(3, 50)); L = [x for x in L if x.name[:2] in ('K1', 'K2', 'M1', 'N1')]
        mn = [min(v[i] for v in P.V) for i in range(3)]; mx = [max(v[i] for v in P.V) for i in range(3)]
        ax = []
        for i in range(3):
            n = max(1, round((mx[i]-mn[i])/st)); ax.append([mn[i]+(mx[i]-mn[i])*j/n for j in range(n+1)])
        pts = [z for z in itertools.product(*ax) if all(ev(c, z) >= 0 for c in P.C)]; cnt = {}; lost = []
        for z in pts:
            nm = next((x.name for x in L if x.fail(z) is None), None)
            if nm is None:
                for p in b.lib:
                    if b.lp(p, z)[0]: nm = 'S'; b.lib.remove(p); b.lib.insert(0, p); break
            if nm is None:
                m = [max(0., float(v)) for v in b.m(z)]
                w, pat, lb = r10c.cpsm([m], b.E, b.closers, 6, tl, floor=float(t)-0.01)
                if pat is not None and w <= float(t)+0.004: b.add(pat)
                if b.lib and any(b.lp(p, z)[0] for p in b.lib[:1]): nm = 'S'; good.append(b.lib[0])
                else: lost.append((tuple(round(float(x), 4) for x in z), round(w, 4), round(lb, 4)))
            cnt[nm] = cnt.get(nm, 0)+1
        print(name, 'points', len(pts), cnt, round(time.time()-T0), 's', flush=True)
        for x in lost: print('   ', *x, flush=True)
    old = pickle.load(open(LIBF, 'rb')) if os.path.exists(LIBF) else []
    pickle.dump(list(dict.fromkeys(good+old))[:300], open(LIBF, 'wb'))
if __name__ == '__main__': main()
