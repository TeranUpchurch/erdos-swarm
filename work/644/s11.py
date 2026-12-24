# Round 11: specs of the reply roots (T = equal cut of the doubles) and driver.
# usage: python s11.py t maxtime tl spec KEY=val ...      spec: T3 | T2
#  T3: r >= t/3, request t/3 of each P_i.   z = (p,q,r,u1,u2,u3,g1,g2), g3 = 1-(u1+u2+u3+g1+g2)   (|G| = 1 inside E1 u E2 u E3 w.l.o.g.)
#  T2: r <= t/3, q >= (t-r)/2, request P1 and (t-r)/2 of P2, P3.   z = (p,q,r,u2,u3,g1,g2), g3 = 1-(u2+u3+g1+g2)
import sys, pickle, os, glob
from c11 import *
import map11, r10b, stat8
E12 = [(0, 1), (0, 2), (1, 2)]+[(i, 3+j) for i in range(3) for j in range(3) if i != j]+[(i, 6+i) for i in range(3)]+[(i, 9+i) for i in range(3)]+[(3+i, 6+i) for i in range(3)]
# atoms: P_i n G (0-2), P_i \ G (3-5), Q_i n G (6-8), Q_i \ G (9-11)
def form(n, c0=0, **k): f = [Fr(0)]*(n+1); f[0] = Fr(c0); return f
def aff(names):
    n = len(names); idx = {x: i+1 for i, x in enumerate(names)}
    def f(c0=0, **k):
        v = [Fr(0)]*(n+1); v[0] = Fr(c0)
        for x, c in k.items(): v[idx[x]] += Fr(c)
        return tuple(v)
    return f
def add(*fs): return tuple(sum(x) for x in zip(*fs))
def sub(f, g): return tuple(a-b for a, b in zip(f, g))
def lib12(n=400):
    out = []
    for f in sorted(glob.glob('c11lib_*.pkl')): out += pickle.load(open(f, 'rb'))
    if not out:
        for f in sorted(glob.glob('sc11_*.pkl')): out += pickle.load(open(f, 'rb'))[:60]
    return list(dict.fromkeys(tuple(x) for x in out if len(x) == 12))[:n]
def libS():
    from score11 import tup
    out = [tup(p) for p in (pickle.load(open('lib11_static.pkl', 'rb')) if os.path.exists('lib11_static.pkl') else [])+r10b.lib6()]
    for f in ('c11S.pkl',):
        if os.path.exists(f): out = pickle.load(open(f, 'rb'))+out
    return list(dict.fromkeys(out))[:250]
def spec(name, t, O):
    o = lambda k, d: Fr(O.get(k, d))
    if name == 'T3':
        nm = 'p q r u1 u2 u3 g1 g2'.split(); f = aff(nm); one = f(1); th = t/3
        lo = [o('PL', '2/5'), o('QL', th), o('RL', th), 0, 0, 0, 0, 0]; hi = [o('PH', '1/2'), o('QH', '1/2'), o('RH', '1/2')]+[1]*5
        g3 = f(1, u1=-1, u2=-1, u3=-1, g1=-1, g2=-1); Q1 = f(1, p=-1, q=-1); Q2 = f(1, p=-1, r=-1); Q3 = f(1, q=-1, r=-1)
        c = [Q1, Q2, Q3, f(-th, r=1, u1=-1), f(-th, q=1, u2=-1), f(-th, p=1, u3=-1), g3, sub(Q1, f(g1=1)), sub(Q2, f(g2=1)), sub(Q3, g3), f(q=1, r=-1), f(p=1, q=-1)]
        u = [f(u1=1), f(u2=1), f(u3=1)]
    if name == 'T2':
        nm = 'p q r u2 u3 g1 g2'.split(); f = aff(nm); th = t/3
        lo = [o('PL', '2/5'), o('QL', '1/5'), o('RL', 0), 0, 0, 0, 0]; hi = [o('PH', '1/2'), o('QH', '1/2'), min(th, o('RH', '1/2'))]+[1]*4
        g3 = f(1, u2=-1, u3=-1, g1=-1, g2=-1); Q1 = f(1, p=-1, q=-1); Q2 = f(1, p=-1, r=-1); Q3 = f(1, q=-1, r=-1); H = Fr(1, 2)
        c = [Q1, Q2, Q3, f(-t/2, q=1, r=H, u2=-1), f(-t/2, p=1, r=H, u3=-1), g3, sub(Q1, f(g1=1)), sub(Q2, f(g2=1)), sub(Q3, g3), f(q=1, r=-1), f(p=1, q=-1)]
        u = [f(), f(u2=1), f(u3=1)]
    if 'SL' in O: c.append(f(-Fr(O['SL']), p=1, q=1, r=1))        # p+q+r >= SL
    if 'SH' in O: c.append(f(Fr(O['SH']), p=-1, q=-1, r=-1))
    if 'DC' in O: c.append(f(2-t, p=-2, q=-1))                      # q <= d(p)
    for x in O.get('X', '').split('|'):                          # extra constraint  c0,cp,cq,cr >= 0
        if x: v = [Fr(y) for y in x.split(',')]; c.append(f(v[0], p=v[1], q=v[2], r=v[3]))
    P = [f(r=1), f(q=1), f(p=1)]; g = [f(g1=1), f(g2=1), g3]; Q = [Q1, Q2, Q3]
    forms = u+[sub(a, b) for a, b in zip(P, u)]+g+[sub(a, b) for a, b in zip(Q, g)]
    root = fromineqs(lo, hi, c); B = [Bd(forms, E12, range(6), 5, t, lib12(), 'main'), Bd(P+Q, stat8.E6, range(3), 6, t, libS(), 'static')]
    pad = lambda F: [tuple(x)+(Fr(0),)*(len(nm)-3) for x in F]
    lins = [(L.name, pad(L.forms)) for L in map11.Kforms(t)]
    M1 = [(t-1, 0, 1, -1), (t-1, 0, 1, 0)]; N1 = [(t-1, 1, 0, -1), (-Fr(1, 20), 0, 1, 0)]
    if 'M1' in O: lins.append(('M1', pad([tuple(Fr(x) for x in f) for f in M1])))
    if 'N1' in O: lins.append(('N1', pad([tuple(Fr(x) for x in f) for f in N1])))
    if 'N2' in O: lins.append(('N2d', pad([tuple(Fr(x) for x in f) for f in [(-Fr(12, 25), 1, 0, 0), (-Fr(1, 5), 0, 1, 0), (1-t, -1, 0, 1), (t-1+Fr(1, 25), 1, 0, -1)]])))
    # (no derived-triple board here: the reduction |G| = 1 inside E1 u E2 u E3 is only valid for boards that cover E1, E2, E3 and G)
    if 'NOS' in O: B, lins = B[:1]+[Bd(P+Q, stat8.E6, range(3), 6, t, [], 'static')], []      # pure T certificate: the main board only
    return root, B, lins
if __name__ == '__main__':
    a = sys.argv; t = Fr(a[1]); O = dict(x.split('=', 1) for x in a[5:]); R, B, lins = spec(a[4], t, O); print(a[4], 't', float(t), O, 'vertices', len(R.V) if R else 'EMPTY', 'lib', len(B[0].pats), flush=True)
    leaves, left, lost = solve(R, B, lins, float(a[2]), float(a[3]), stoplost=int(O.get('LOST', 6)), mindiam=float(O.get('MD', 0.003)))
    us = sorted(B[0].used, key=lambda i: -B[0].used[i]); print('used patterns', len(us), [B[0].used[i] for i in us][:20])
    fn = 'c11lib_%s.pkl' % O.get('LIB', 'x'); old = pickle.load(open(fn, 'rb')) if os.path.exists(fn) else []
    pickle.dump(list(dict.fromkeys([B[0].pats[i] for i in us]+old+B[0].pats[-60:]))[:500], open(fn, 'wb'))
    S = B[1]; us = sorted(S.used, key=lambda i: -S.used[i]); old = pickle.load(open('c11S.pkl', 'rb')) if os.path.exists('c11S.pkl') else []; pickle.dump(list(dict.fromkeys([S.pats[i] for i in us]+old))[:300], open('c11S.pkl', 'wb'))
    from collections import Counter; print('tests', Counter(x if isinstance(x, str) else B[x[0]].name for _, x in leaves))
    if left: print('LEFT', [([round(float(x), 3) for x in cent(Q)], len(Q.V)) for Q in left[:12]])
    pickle.dump({'spec': a[4], 't': t, 'opt': O, 'leaves': [(Q.path, x) for Q, x in leaves], 'left': [Q.path for Q in left]}, open('c11_%s_%s.pkl' % (O.get('OUT', a[4]), str(t).replace('/', '_')), 'wb'))
