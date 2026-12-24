# Independent random audit of Theorem L5 (t = 277/400): cert11_* and cert12_P_B.
# Profiles are sampled in each root; reply states of Lemma T and member states of Lemma U are sampled from the
# DEFINITIONS (sizes, |G| = k or <= k, gap rule, Lemma A, extremality), not from the checker's case polytopes.
# Each sampled state must lie in a leaf whose test holds AT the state (loads by scipy LP, K1+ from the stated inequalities).
import sys, pickle, random, glob
ARGS = sys.argv[1:]
sys.argv = ['verify11.py', '277', '400']
import verify11 as V
from scipy.optimize import linprog
v10 = V.v10
t = float(V.t); DL = 0.42; R = random.Random(11)
NPROF = int(ARGS[0]) if ARGS else 400
NST = 25
def ev(c, z): return float(c[0]) + sum(float(a) * x for a, x in zip(c[1:], z))
def masks(f): return [S for S in range(1, 64) if f >> S & 1]
def load(pat, E, m, s):
    if min(m) < -1e-9: return 9.0
    for u, v in E:            # validity of the pattern, re-derived here
        for S in masks(pat[u]):
            for T in masks(pat[v]): assert S & T, 'pattern not cross-intersecting'
    act = [a for a in range(len(m)) if m[a] > 1e-12]
    var = [(a, S) for a in act for S in masks(pat[a])]; nv = len(var) + 1
    if any(not masks(pat[a]) for a in act): return 9.0
    A_ub = [[1.0 if S >> j & 1 else 0.0 for a, S in var] + [-1.0] for j in range(s)]
    A_eq = [[1.0 if aa == a else 0.0 for aa, S in var] + [0.0] for a in act]
    r = linprog([0] * (nv - 1) + [1], A_ub=A_ub, b_ub=[0.0] * s, A_eq=A_eq or None, b_eq=[m[a] for a in act] or None, bounds=[(0, None)] * nv, method='highs')
    return r.fun if r.status == 0 else 9.0
E6, E12 = V.E6, V.E12
def K1plus(z):
    for i in range(3):
        x = z[i]; s = sum(z) - x
        if x + s <= t + 1e-12 and 9 * x + 2 * s <= 15 * t - 5 + 1e-12 and 6 * t - 2 - 3 * x - 2 * s >= -1e-12 and 3 * s <= 3 * t - 1 + 1e-12: return True
    return False
def six(x, y, z): return [x, y, z, 1 - y - z, 1 - x - z, 1 - x - y]
def inleaf(path, v): return all(ev(c, v) >= -1e-12 for c in path)
def bbox(C, n):
    A = [[-float(x) for x in c[1:]] for c in C]; b0 = [float(c[0]) for c in C]; lo = []; hi = []
    for i in range(n):
        e = [0.0] * n; e[i] = 1.0; lo.append(linprog(e, A_ub=A, b_ub=b0, bounds=[(None, None)] * n, method='highs').fun)
        e[i] = -1.0; hi.append(-linprog(e, A_ub=A, b_ub=b0, bounds=[(None, None)] * n, method='highs').fun)
    return lo, hi
def simplex_sample(caps, total, exact):
    """random point with 0 <= x_i <= caps_i and sum = total (exact) or <= total; mixes uniform and greedy-corner draws"""
    n = len(caps)
    for _ in range(2000):
        if R.random() < 0.3:      # greedy fill in random order: corners and edges
            x = [0.0] * n; left = total if exact else total * R.random(); o = list(range(n)); R.shuffle(o)
            for i in o: x[i] = min(caps[i], left * (1 if R.random() < 0.6 else R.random())); left -= x[i]
            if exact and left > 1e-12: continue
            return x
        x = [R.uniform(0, c) for c in caps]
        if exact:
            j = R.randrange(n); x[j] = total - (sum(x) - x[j])
            if 0 <= x[j] <= caps[j]: return x
        elif sum(x) <= total: return x
    return None
STAT = {'prof': 0, 'states': 0, 'excluded': 0, 'worst': 0.0}
def check_test(test, v, at_main, der, piece_lin):
    """test at a state v; at_main = main-board atoms; der[i] = derived triple sizes for a fully avoided P_i"""
    if isinstance(test, str):
        if '@' in test:
            kn, i = test.split('@'); assert kn.startswith('K1'); return K1plus(der['K', int(i)])
        return all(ev(f, v[:3]) >= -1e-12 for f in piece_lin[test][0])
    b, pat = test
    if b == 0: L = load(pat, E12, at_main, 5)
    else: L = load(pat, E6, six(*der['S', b]), 6)
    STAT['worst'] = max(STAT['worst'], L if L < 9 else 0); return L <= t + 1e-9
def reply_states(z, A, leaves, lin):
    p, q, r = z; P = [r, q, p]; Q = [1 - p - q, 1 - p - r, 1 - q - r]; a = [ev(f, z) for f in A]
    assert all(-1e-12 <= a[i] <= P[i] + 1e-12 for i in range(3)) and p + q + r <= 2 - t + 1e-12 and abs(sum(a) - t) < 1e-12
    act = [i for i in range(3) if tuple(A[i]) != tuple(V.F(0, 0, 0, 1) if i == 0 else V.F(0, 0, 1, 0) if i == 1 else V.F(0, 1, 0, 0))]
    for _ in range(NST):
        x = simplex_sample([P[i] - a[i] if i in act else 0.0 for i in range(3)] + Q, 1.0, True)
        if x is None: continue
        u, g = x[:3], x[3:]; v = list(z) + [u[i] for i in act] + g[:2]
        at = u + [P[i] - u[i] for i in range(3)] + g + [Q[i] - g[i] for i in range(3)]
        hits = [tt for path, tt in leaves if inleaf(path, v)]; assert hits, ('reply state uncovered', z, x)
        assert any(check_test(tt, v, at, None, lin) for tt in hits), ('reply test fails', z, x); STAT['states'] += 1
def gap_states(z, req, trees, lin):
    A, FO = req; p, q, r = z; atom = [r, q, p, 1 - p - q, 1 - p - r, 1 - q - r]; a = [ev(f, z) for f in A]
    assert abs(sum(a) - t) < 1e-12 and all(-1e-12 <= a[i] <= atom[i] + 1e-12 for i in range(6))
    MEM = {0: (1, 2, 3), 1: (0, 2, 4), 2: (0, 1, 5)}
    full3 = [i for i in range(3) if tuple(A[i]) == tuple([V.F(0, 0, 0, 1), V.F(0, 0, 1, 0), V.F(0, 1, 0, 0)][i])]
    act = [i for i in range(6) if tuple(A[i]) != tuple([V.F(0, 0, 0, 1), V.F(0, 0, 1, 0), V.F(0, 1, 0, 0), V.F(1, -1, -1, 0), V.F(1, -1, 0, -1), V.F(1, 0, -1, -1)][i])]
    for h in FO: assert sum(atom[i] - a[i] for i in MEM[h]) <= p + 1e-12
    dist = min(DL, 2 - t - 2 * p)
    for _ in range(NST * 4):
        x = simplex_sample([atom[i] - a[i] if i in act else 0.0 for i in range(6)], 1.0, R.random() < 0.5)
        if x is None: continue
        T = [sum(x[i] for i in MEM[h]) for h in range(3)]
        lab = [Th >= p for Th in T]
        # what a real member G can be (Lemma U (1)-(3)); states violating it are impossible and skipped
        if any(dist < T[h] < p for h in range(3)) or any(lab[h] for h in FO): STAT['excluded'] += 1; continue
        if any(i in full3 and not lab[j] and not lab[l] for i, (j, l) in ((0, (1, 2)), (1, (0, 2)))): STAT['excluded'] += 1; continue
        if 2 in full3 and not lab[0] and not lab[1] and max(T[0], T[1]) < q: STAT['excluded'] += 1; continue
        name = ''.join('c' if c else 'd' for c in lab)
        names = [name + str(h + 1) for h in (0, 1) if T[h] >= q] if (2 in full3 and not lab[0] and not lab[1]) else [name]
        v = list(z) + [x[i] for i in act]
        at = x[:3] + [atom[i] - x[i] for i in range(3)] + x[3:] + [atom[i] - x[i] for i in (3, 4, 5)]
        pairof = {0: (1, 2), 1: (0, 2), 2: (0, 1)}; der = {}
        for b, i in enumerate(full3): der['S', b + 1] = der['K', i + 1] = (atom[i], T[pairof[i][0]], T[pairof[i][1]])
        ok = False
        for nm in names:
            hits = [tt for path, tt in trees.get(nm, []) if inleaf(path, v)]
            for tt in hits: ok = ok or check_test(tt, v, at, der, lin)
            if ok: break
        assert ok, ('gap state fails', z, req[1], name, x); STAT['states'] += 1
def profile(name, leaves, piece):
    root = v10.prof_root(piece); lin = V.lin_tests(piece)
    if piece == 'B': lin.pop('N2d')
    lo, hi = bbox(root, 3); got = 0; tries = 0
    while got < NPROF and tries < 10 ** 6:
        tries += 1; z = [R.uniform(lo[i], hi[i]) for i in range(3)]
        if not all(ev(c, z) >= 0 for c in root): continue
        got += 1; hits = [tt for path, tt in leaves if inleaf(path, z)]; assert hits, ('profile uncovered', name, z); ok = False
        for tt in hits:
            if isinstance(tt, str): ok = ok or all(ev(f, z) >= -1e-12 for f in lin[tt][0])
            elif tt[0] == 'S': L = load(tt[1], E6, [z[2], z[1], z[0], 1 - z[0] - z[1], 1 - z[0] - z[2], 1 - z[1] - z[2]], 6); STAT['worst'] = max(STAT['worst'], L if L < 9 else 0); ok = ok or L <= t + 1e-9
            elif tt[0] == 'reply': reply_states(z, tt[1], tt[2], lin); ok = True
            else: gap_states(z, tt[1], tt[2], lin); ok = True
            if ok: break
        assert ok, ('profile test fails', name, z)
    STAT['prof'] += got; print(name, 'profiles', got, 'states so far', STAT['states'], 'excluded', STAT['excluded'], 'worst %.5f' % STAT['worst'], flush=True)
def lemma(name, leaves):
    n, cs, boards, der, pos = v10.rep_root(name[2:]); lo, hi = bbox(cs, n); got = 0; tries = 0
    while got < NPROF and tries < 2 * 10 ** 6:
        tries += 1; z = [R.uniform(lo[i], hi[i]) for i in range(n)]
        if not all(ev(c, z) >= 0 for c in cs): continue
        got += 1; hits = [tt for path, tt in leaves if inleaf(path, z)]; assert hits, ('uncovered', name, z); ok = False
        for tt in hits:
            if isinstance(tt, str): ok = ok or K1plus([float(x) for x in der(z)])
            else:
                b, pat = tt; E, mf, s = boards[b]; m = mf(z) if mf else v10.mass6(*der(z))
                L = load(pat, E, [float(x) for x in m], s); STAT['worst'] = max(STAT['worst'], L if L < 9 else 0); ok = ok or L <= t + 1e-9
        assert ok, ('lemma test fails', name, z)
    print(name, 'n=%d sampled %d of %d tries, worst %.5f' % (n, got, tries, STAT['worst']), flush=True)
for fn in sorted(glob.glob('cert11_*_277_400.pkl')) + ['cert12_P_B_277_400.pkl']:
    nm = fn.split('_', 1)[1].rsplit('_277_400', 1)[0]; D = pickle.load(open(fn, 'rb'))
    if nm.startswith('P_'): profile(nm, D['leaves'], nm[2:])
    else: lemma(nm, D['leaves'])
print('ALL SAMPLED OK', STAT)
