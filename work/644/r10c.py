# Round 10: better cell solver for the multi-board certifier (patterns from CP-SAT at UNCOVERED VERTICES; true lower bounds => "LOST" states).
# usage: python r10c.py tnum tden dlnum dlden maxtime mindiam csecs [KEY=val ...] lemma ...
import sys, pickle, os, time
from ortools.sat.python import cp_model
import r10b
from r10b import *
def cpsm(ms, E, closers, s, tl, N=400, floor=None, workers=3):
    """one pattern for all mass vectors ms, minimise the max load. returns value, pattern, lower bound"""
    full = (1 << s)-1; masks = range(1, full+1); M = cp_model.CpModel(); A = len(ms[0]); hub = [a for a in range(A) if a not in closers]
    y = {(a, S): M.NewBoolVar('') for a in range(A) for S in masks}; nb = {a: [v if u == a else u for u, v in E if a in (u, v)] for a in range(A)}
    for u, v in E:
        for S in masks:
            for T in masks:
                if not S & T: M.AddBoolOr([y[u, S].Not(), y[v, T].Not()])
    L = M.NewIntVar(int((floor or 0)*N), 2*N, ''); first = True
    for m in ms:
        x = {}
        for a in range(A):
            w = int(round(m[a]*N))
            for S in masks: x[a, S] = M.NewIntVar(0, w, ''); M.Add(x[a, S] <= w*y[a, S])
            M.Add(sum(x[a, S] for S in masks) == w)
        Ls = [sum(x[a, S] for a in range(A) for S in masks if S >> j & 1) for j in range(s)]
        for l in Ls: M.Add(l <= L)
        if first:
            for j in range(s-1): M.Add(Ls[j] >= Ls[j+1])
        first = False
    M.Minimize(L); sv = cp_model.CpSolver(); sv.parameters.max_time_in_seconds = tl; sv.parameters.num_workers = workers
    st = sv.Solve(M)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE): return 9, None, 0
    return sv.Value(L)/N, [minimal([S for S in masks if sv.Value(y[a, S])]) for a in range(A)], sv.BestObjectiveBound()/N
def solve2(P0, M, lins, mindiam=0.004, tl=10, maxtime=55, stoplost=12, log=True):
    T0 = time.time(); stack = [P0]; leaves = []; left = []; lost = []; t = float(M.t); nf = [0, 0.0]; tried = set()
    mv = lambda b, z: [max(0., float(v)) for v in b.m(z)]
    while stack:
        P = stack.pop()
        if time.time()-T0 > maxtime or len(lost) >= stoplost: left += [P]+stack; break
        n = len(P.V); c = cent(P); done = False
        while not done:
            best = None; covered = [False]*n
            for L in lins:
                bad = [L.fail(v) for v in P.V]; k = sum(f is not None for f in bad)
                for i, f in enumerate(bad): covered[i] |= f is None
                if k == 0: leaves.append((P, L.name)); done = True; break
                if L.fail(c) is None and (best is None or k < best[0]): best = (k, next(f for f in bad if f is not None), None)
            if done: break
            for ip in list(M.lib):
                nf0 = 0; fl = None; lim = best[0] if best else n+1; un = [i for i in range(n) if not covered[i]]
                order = un+[i for i in range(n) if covered[i]]
                for i in order:
                    ok, lam = M.lp(ip, P.V[i])
                    if ok: covered[i] = True
                    else:
                        nf0 += 1; fl = lam if lam is not None else fl
                        if nf0 >= lim and all(covered[j] for j in un): break
                        if nf0 > lim+25 and nf0 > lim: break
                if nf0 == 0: leaves.append((P, ip)); M.lib.remove(ip); M.lib.insert(0, ip); M.used.add(ip); done = True; break
                if fl is not None and nf0 < lim and M.lp(ip, c)[0]: best = (nf0, M.cutform(ip, fl, c), ip)
            if done: break
            un = [i for i in range(n) if not covered[i] and P.V[i] not in tried]
            if un and time.time()-T0 < maxtime:
                # farthest-first uncovered vertex, with the centre as second state
                i = max(un, key=lambda i: sum(abs(float(a-b)) for a, b in zip(P.V[i], c))); z = P.V[i]; tried.add(z); got = False
                for bi, b in enumerate(M.B):
                    T1 = time.time(); zz = tuple((49*a+b_)/50 for a, b_ in zip(z, c)); ms = [mv(b, z)]+([mv(b, c)] if bi == 0 else [])
                    w, pat, lb = cpsm(ms, b.E, b.closers, b.s, tl, floor=t-0.01); nf[0] += 1; nf[1] += time.time()-T1
                    if pat is None: continue
                    if bi == 0 and w > t-0.002: # the centre may be the problem: only the vertex
                        w, pat, lb = cpsm(ms[:1], b.E, b.closers, b.s, tl, floor=t-0.01); nf[0] += 1; nf[1] += time.time()-T1
                        if pat is None: continue
                    if bi == 0: lbm = lb; wm = w
                    if w <= t+0.004: pat = b.add(pat); M.sync(); got = got or b.lp(pat, z)[0]
                    if got: break
                if not got: lost.append((z, wm, lbm));
                if log and not got: print('   LOST?', [round(float(x), 4) for x in z], 'main %.4f lb %.4f' % (wm, lbm), round(time.time()-T0), flush=True)
                if got: continue
            break
        if done: continue
        if all(v in tried for v in P.V if False): pass
        if diam(P) <= mindiam: left.append(P); continue
        A = B = None
        if best: A = cut(P, best[1]); B = cut(P, neg(best[1]))
        if A is None or B is None or A is P or B is P:
            nn = len(P.V[0]); rng = [(max(v[i] for v in P.V)-min(v[i] for v in P.V), i) for i in range(nn)]; L, i = max(rng)
            mid = min(v[i] for v in P.V)+L/2; mid = mid.limit_denominator(2000) if L > Fr(1, 100) else mid
            f = [Fr(0)]*(nn+1); f[0] = -mid; f[i+1] = Fr(1); A = cut(P, tuple(f)); B = cut(P, neg(tuple(f)))
        stack += [Q for Q in (A, B) if Q is not None]
    M.save(); print('  leaves', len(leaves), 'left', len(left), 'lost', len(lost), 'lib', len(M.lib), 'finds', nf[0], round(nf[1], 1), 's  total', round(time.time()-T0, 1), flush=True)
    return leaves, left
def pspec(name, t, dl):
    import r10, stat8
    P = from_ineqs(*r10.pieces(t, dl)[name]); b = r10b.CB(stat8.MASS, stat8.E6, 6, t, [3, 4, 5], None)
    for f in ['lib10_S_%s.pkl' % name]+['map10_lib_x']:
        if os.path.exists(f):
            for p in pickle.load(open(f, 'rb')): b.add(p)
    return P, [b], r10.tests(t, name, Fr(OPT.get('band', '3/50')))
def run2(name, t, dl, mt, md, tl):
    P, B, lins = pspec(name[2:], t, dl) if name.startswith('P_') else spec(name, t, dl); print(name, 't', float(t), 'dl', float(dl), OPT, len(P.V) if P else 'EMPTY', flush=True)
    if P is None: return [], []
    M = Multi(B, name+OPT.get('TY', '')); leaves, left = solve2(P, M, lins, md, tl, mt)
    for Q in sorted(left, key=diam)[::-1][:5]: print('   LEFT', [round(float(x), 4) for x in cent(Q)], 'diam', round(diam(Q), 4), len(Q.V), flush=True)
    pickle.dump({'name': name, 't': t, 'dl': dl, 'opt': dict(OPT), 'leaves': [(Q.path, x) for Q, x in leaves], 'left': [Q.path for Q in left]},
                open('certm_%s%s%s_%d_%d.pkl' % (name, OPT.get('TY', ''), OPT.get('KEY', ''), t.numerator, t.denominator), 'wb'))
    return leaves, left
if __name__ == '__main__':
    a = sys.argv; t = Fr(int(a[1]), int(a[2])); dl = Fr(int(a[3]), int(a[4]))
    for x in a[8:]:
        if '=' in x: k, v = x.split('='); OPT[k] = v
        else: run2(x, t, dl, float(a[5]), float(a[6]), float(a[7]))
