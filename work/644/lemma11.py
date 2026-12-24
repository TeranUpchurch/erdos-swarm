# Round 11: certificate trees for the reply lemmas M1, M1L, N1, N1L, N2d at t with the new engine: cert11_<name>_<t>.pkl
# usage: python lemma11.py tnum tden maxtime name ...        names: R_M1 R_M1L R_N1 R_N1L X_N2d
import sys, pickle, time
a = sys.argv[:]; sys.argv = ['x', a[1], a[2], '21', '50']
import verify10 as v10
from cells11 import *
t = Fr(int(a[1]), int(a[2]))
def affine(fn, n):
    z0 = [Fr(0)]*n; b = fn(z0); cols = [fn([Fr(int(i == j)) for i in range(n)]) for j in range(n)]
    return [tuple([Fr(b[k])]+[cols[j][k]-b[k] for j in range(n)]) for k in range(len(b))]
for nm in a[4:]:
    n, cs, boards, der, pos = v10.rep_root(nm[2:] if nm.startswith('R_') else nm); lo = [-cs[2*i][0] for i in range(n)]; hi = [cs[2*i+1][0] for i in range(n)]
    R = fromineqs(lo, hi, cs[2*n:]); B = []; lins = []; T0 = time.time()
    for E, mf, s in boards:
        if mf: B.append(Bd(affine(mf, n), E, {5: [0, 1, 2, 4], 7: [0, 1, 2, 4, 5]}[max(max(e) for e in E)], s, t, [], 'main'))
        else:
            fm = affine(lambda z: v10.mass6(*der(z)), n); B.append(Bd(fm, E, [0, 1, 2], s, t, libS(), 'der'))
            for L in map11.Kforms(t):       # profile order (p,q,r) = sizes in any fixed order of the three pairs
                lins.append((L.name, [tuple(f[0]*(1 if j == 0 else 0)+sum(f[1+i]*fm[i][j] for i in range(3)) for j in range(n+1)) for f in L.forms]))
    lf = 'c11lem_%s.pkl' % nm
    if os.path.exists(lf):
        for p in pickle.load(open(lf, 'rb')): B[0].add(p)
    leaves, left, lost = solve(R, B, lins, float(a[3]), 5, stoplost=3, mindiam=0.002)
    pickle.dump([B[0].pats[i] for i in sorted(B[0].used, key=lambda i: -B[0].used[i])]+B[0].pats[-40:], open(lf, 'wb'))
    print(nm, 't', float(t), 'leaves', len(leaves), 'LEFT', len(left), [[round(float(x), 3) for x in cent(P)] for P in left[:4]], round(time.time()-T0), 's', flush=True)
    if not left: pickle.dump({'t': t, 'name': nm, 'leaves': [(P.path, x) for P, x in leaves]}, open('cert11_%s_%d_%d.pkl' % (nm, t.numerator, t.denominator), 'wb'))
