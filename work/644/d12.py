# Round 12: Lemma D (request P2 + (1-p-q) of P3 + S3 in P1) on a profile box, with the round-11 engine.
# usage: python d12.py tnum tden secs tl type a,b,ql,qh,rl,rh ...     type c | d       (constraints r >= p+t-1, q >= r, q <= d(p))
import sys, pickle, time, os, glob
a = sys.argv[:]; sys.argv = ['x', a[1], a[2], '21', '50']
import verify10 as v10
from cells11 import *
t = Fr(int(a[1]), int(a[2])); HUB10 = [0, 1, 2, 3, 4]
def affine(fn, n):
    z0 = [Fr(0)]*n; b = fn(z0); cols = [fn([Fr(int(i == j)) for i in range(n)]) for j in range(n)]
    return [tuple([Fr(b[k])]+[cols[j][k]-b[k] for j in range(n)]) for k in range(len(b))]
def root(ty, box, extra=()):
    """profile box (a,b,ql,qh,rl,rh) and extra constraints on (p,q,r) as forms (c0,cp,cq,cr)"""
    v10.DBOX[0] = (box[0], box[1], box[2], box[4]); n, cs, boards, der, pos = v10.rep_root('X_D0'+ty)
    up = lambda f: (Fr(f[0]), Fr(f[2]), Fr(f[1]), Fr(f[3]))+(Fr(0),)*5
    more = [up((box[3], 0, -1, 0)), up((box[5], 0, 0, -1))]+[up(f) for f in extra]
    lo = [-cs[2*i][0] for i in range(n)]; hi = [cs[2*i+1][0] for i in range(n)]
    return fromineqs(lo, hi, cs[2*n:]+more), n, boards, der
def setup(ty, box, pats, extra=()):
    R, n, boards, der = root(ty, box, extra)
    if R is None: return None, None, None
    fm = affine(lambda z: v10.mass6(*der(z)), n); B = [Bd(affine(v10.massD, n), boards[0][0], HUB10, 5, t, pats, 'main'), Bd(fm, boards[1][0], [0, 1, 2], 6, t, libS(), 'der')]
    lins = [(L.name, [tuple(f[0]*(1 if j == 0 else 0)+sum(f[1+i]*fm[i][j] for i in range(3)) for j in range(n+1)) for f in L.forms]) for L in map11.Kforms(t)]
    return R, B, lins
def lib(ty):
    out = []
    for f in sorted(glob.glob('d12lib_%s*.pkl' % ty)): out += pickle.load(open(f, 'rb'))
    return list(dict.fromkeys(out))
if __name__ == '__main__':
    secs = float(a[3]); tl = float(a[4]); ty = a[5]
    for s in a[6:]:
        box = [Fr(x) for x in s.split(',')]; T0 = time.time(); R, B, lins = setup(ty, box, lib(ty)[:300])
        if R is None: print(s, ty, 'EMPTY'); continue
        leaves, left, lost = solve(R, B, lins, secs, tl, stoplost=5, mindiam=0.003)
        fn = 'd12lib_%s_%d.pkl' % (ty, os.getpid()); us = sorted(B[0].used, key=lambda i: -B[0].used[i])
        pickle.dump(list(dict.fromkeys([B[0].pats[i] for i in us]+B[0].pats[-60:])), open(fn, 'wb'))
        print(s, ty, 'verts', len(R.V), 'leaves', len(leaves), 'LEFT', len(left), [[round(float(x), 3) for x in cent(P)] for P in left[:4]], round(time.time()-T0), 's', flush=True)
        for v, pr in lost: print('   lost', [round(float(x), 4) for x in v], pr)
