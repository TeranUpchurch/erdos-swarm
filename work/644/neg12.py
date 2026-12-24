# Round 12: negative controls for verify12.py:  python neg12.py tnum tden      (tampered gap leaves / trees must be rejected) + random interior samples
import sys, random
a = sys.argv[:]; sys.argv = ['verify12.py', a[1], a[2]]
import verify12 as V
from verify12 import *
D = pickle.load(open('cert12_P_B_%d_%d.pkl' % (t.numerator, t.denominator), 'rb')); root = v10.prof_root('B'); lin = lin_tests('B'); lin.pop('N2d'); got = []
walk(build(root[:6], root[6:]), D['leaves'], lambda X, T: got.append((X, T)))
def rej(nm, f):
    try: f(); print('NOT REJECTED', nm); return False
    except (AssertionError, KeyError, IndexError) as e: print('rejected', nm, str(e)[:70]); return True
size = lambda T: sum(len(x) for x in T[2].values() if x); cand = sorted([g for g in got if not isinstance(g[1], str) and g[1][0] == 'gap' and any(x and len(x) > 1 for x in g[1][2].values())], key=lambda g: size(g[1]))[:3]; ok = True
for X, T in cand:
    gap_leaf(X, T[1], T[2], lin); A, FO = T[1]; tr = T[2]; key = [k for k in tr if tr[k] and len(tr[k]) > 1][0]
    ok &= rej('case removed', lambda: gap_leaf(X, T[1], {k: v for k, v in tr.items() if k != key}, lin))
    ok &= rej('leaf removed', lambda: gap_leaf(X, T[1], {**tr, key: tr[key][1:]}, lin))
    big = [i for i in range(3) if any(ev(A[i], v) > 0 for v in X.V)][0]; A2 = list(A); A2[big] = tuple([A[big][0]-Fr(1, 100)]+list(A[big][1:])); ok &= rej('request smaller', lambda: gap_leaf(X, (tuple(A2), FO), tr, lin))
    j = [i for i, (p, x) in enumerate(tr[key]) if not isinstance(x, str)]
    if j:
        L = list(tr[key]); p, (b, pat) = L[j[0]]; L[j[0]] = (p, (b, tuple(1 << 1 for _ in pat))); ok &= rej('pattern replaced by one row', lambda: gap_leaf(X, T[1], {**tr, key: L}, lin))
        L = list(tr[key]); q = list(pat); q[0] |= 1 << 1; q[1] |= 1 << 2; q[2] |= 1 << 4; L[j[0]] = (p, (b, tuple(q))); ok &= rej('non-crossing masks', lambda: gap_leaf(X, T[1], {**tr, key: L}, lin))
ok &= rej('profile leaf removed', lambda: walk(build(root[:6], root[6:]), D['leaves'][1:], lambda X, T: None))
# coverage by sampling: random profiles of piece B lie in some leaf cell
rng = random.Random(1); lam = (2-t)/3; b = 1-2*t/3; n = miss = 0
while n < 3000:
    p = lam+(b-lam)*Fr(rng.randint(0, 10**6), 10**6); m = min(DL, 2-t-2*p); q = m*Fr(rng.randint(0, 10**6), 10**6); r = q*Fr(rng.randint(0, 10**6), 10**6); n += 1; z = (p, q, r)
    if not any(all(ev(c, z) >= 0 for c in X.C) for X, _ in got): miss += 1
print('samples', n, 'uncovered', miss); print('NEGATIVE CONTROLS', 'OK' if ok and not miss else 'FAILED')
