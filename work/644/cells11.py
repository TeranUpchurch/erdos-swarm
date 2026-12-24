# Round 11: certificate builder.  Stage 1: bisect a profile piece (3-dim) into cells; a cell is a leaf if a linear lemma or one static pattern
# holds at all its vertices; cells of diameter <= dm that are still open go to stage 2.  Stage 2: per open cell one request (affine in the
# profile) and a certified tree on the reply polytope {(profile, u1,u2,u3,g1,g2)} (main 5-row board, static board, linear lemmas); if every
# request fails the cell is bisected.   usage: python cells11.py t piece part nparts dm secs_per_try maxtime [tl]
# output: cells11_<piece>_<t>_<part>.pkl  (dict: cell path -> result); rerunning resumes.
import sys, pickle, os, time
from s11 import *
import r10
DL = Fr(21, 50)
def lins3(t, piece):
    out = [(L.name, L.forms) for L in map11.Kforms(t)]; F = lambda *x: tuple(Fr(y) for y in x)
    out.append(('M1', [F(t-1, 0, 1, -1), F(t-1, 0, 1, 0)]))
    if piece in ('B', 'LL', 'light'): out.append(('N1', [F(t-1, 1, 0, -1), F(-Fr(1, 20), 0, 1, 0)]))
    # (N2d is not used: its reply root fails at t = 0.69, value > t proved at (q,p,r) = (0.2075,0.48,0.2075))
    return out
def root3(t, piece):
    lo, hi, cs = r10.pieces(t, DL)[piece]; P = fromineqs(lo, hi, cs); return P
MASS3 = [tuple(Fr(x) for x in m) for m in stat8.MASS]
def requests(t):
    """name -> three affine forms (c0,p,q,r): the amounts avoided in P1, P2, P3"""
    F = lambda *x: tuple(Fr(y) for y in x); h = Fr(1, 2); th = Fr(1, 3); S = F(0, 1, 1, 1); m = [F(0, 0, 0, 1), F(0, 0, 1, 0), F(0, 1, 0, 0)]; T = [F(t*th, 0, 0, 0)]*3
    lin = lambda *z: tuple(sum(Fr(c)*f[i] for c, f in z) for i in range(4)); one = F(1, 0, 0, 0)
    E = [lin((1, x), (-th, S), (t*th, one)) for x in m]; mix = lambda a: [lin((1-a, x), (a, y)) for x, y in zip(T, E)]
    out = {'T': T, 'T2': [m[0], lin((t*h, one), (-h, m[0])), lin((t*h, one), (-h, m[0]))], 'TE': mix(h), 'TE4': mix(Fr(1, 4)), 'E': E, 'T-': mix(-Fr(1, 4)), 'TE34': mix(Fr(3, 4))}
    out['T1'] = [m[0], m[1], lin((t, one), (-1, m[0]), (-1, m[1]))]
    out['D'] = [lin((t-1, one), (1, m[2])), m[1], lin((1, one), (-1, m[2]), (-1, m[1]))]
    for L in (2, 1, 0):
        o = [i for i in range(3) if i != L]
        for f in (h, th, 2*th, Fr(1, 4), Fr(3, 4)):
            a = [None]*3; a[L] = m[L]; a[o[0]] = lin((t*f, one), (-f, m[L])); a[o[1]] = lin((t*(1-f), one), (-(1-f), m[L])); out['F%d_%s' % (L+1, f)] = a
    return out
def reply_root(t, piece_constraints, box3, A):
    """box3 = (lo,hi) of the profile cell; piece_constraints = all constraints on (p,q,r) of the cell; A = request forms.  Coordinates:
    p,q,r, then u_i for each i with a_i != m_i identically, then g1,g2; g3 = 1 - rest."""
    m = [(0, 0, 0, 1), (0, 0, 1, 0), (0, 1, 0, 0)]; act = [i for i in range(3) if tuple(A[i]) != tuple(Fr(x) for x in m[i])]
    nm = ['p', 'q', 'r']+['u%d' % (i+1) for i in act]+['g1', 'g2']; f = aff(nm); ex = lambda c: tuple(Fr(x) for x in c)+(Fr(0),)*(len(nm)-3)
    u = [f(**{'u%d' % (i+1): 1}) if i in act else f() for i in range(3)]; g3 = sub(f(1), add(u[0], u[1], u[2], f(g1=1), f(g2=1))); g = [f(g1=1), f(g2=1), g3]
    P = [f(r=1), f(q=1), f(p=1)]; Q = [f(1, p=-1, q=-1), f(1, p=-1, r=-1), f(1, q=-1, r=-1)]
    cs = [ex(c) for c in piece_constraints]+Q+[sub(sub(P[i], ex(A[i])), u[i]) for i in act]+[g3]+[sub(Q[i], g[i]) for i in range(3)]
    n = len(nm); lo = list(box3[0])+[Fr(0)]*(n-3); hi = list(box3[1])+[Fr(1)]*(n-3)
    forms = u+[sub(a, b) for a, b in zip(P, u)]+g+[sub(a, b) for a, b in zip(Q, g)]
    return lo, hi, cs, forms, P+Q
def tryreq(t, cell, A, lins, secs, tl, libs, log=False):
    lo = [min(v[i] for v in cell.V) for i in range(3)]; hi = [max(v[i] for v in cell.V) for i in range(3)]
    l, h, cs, forms, st = reply_root(t, cell.C, (lo, hi), A); R = fromineqs(l, h, cs)
    if R is None: return None
    n = len(l); pad = lambda F: [tuple(x)+(Fr(0),)*(n-3) for x in F]
    B = [Bd(forms, E12, range(6), 5, t, [], 'main'), Bd(st, stat8.E6, range(3), 6, t, [], 'static')]
    for b, lb in zip(B, libs):
        for p in lb: b.add(p)
    leaves, left, lost = solve(R, B, [(a, pad(f)) for a, f in lins], secs, tl, stoplost=1, mindiam=0.002, log=log)
    for b, lb in zip(B, libs):
        us = sorted(b.used, key=lambda i: -b.used[i]); new = [b.pats[i] for i in us]; lb[:] = list(dict.fromkeys(new+lb+b.pats[len(lb):]))[:260]
    return leaves, left, lost, R
def bis(P):
    ext = P.F.max(0)-P.F.min(0); j = int(np.argmax(ext[:])); mid = Fr(float(P.F[:, j].min()+ext[j]/2)).limit_denominator(1000); f = [Fr(0)]*len(P.F[0]); f[0] = -mid; f[j] = Fr(1)
    return [Q for Q in (cut(P, tuple(f)), cut(P, tuple(-x for x in f))) if Q is not None]
def stage1(t, piece, dm):
    st = Bd(MASS3, stat8.E6, range(3), 6, t, libS(), 'static'); L = lins3(t, piece); stack = [root3(t, piece)]; leaves = []; op = []
    while stack:
        P = stack.pop(); r = simple(P, st, L)
        if r is not None: leaves.append((P, r)); continue
        if (P.F.max(0)-P.F.min(0)).max() <= dm: op.append(P)
        else: stack += bis(P)
    return leaves, op
def simple(P, st, L):
    for nm, fs in L:
        if all(ev(f, v) >= 0 for f in fs for v in P.V): return nm
    M = np.maximum(0, P.F @ st.f.T)
    while True:
        c = st.viol(M).sum(1); i = int(np.argmin(c))
        if c[i]: return None
        if all(st.lp(i, M[k], P.V[k]) for k in range(len(P.V))): return ('S', st.pats[i])
def main():
    a = sys.argv; t = Fr(a[1]); piece = a[2]; pt, np_ = int(a[3]), int(a[4]); dm = float(a[5]); secs = float(a[6]); mt = float(a[7]); tl = float(a[8]) if len(a) > 8 else 3
    T0 = time.time(); leaves, op = stage1(t, piece, dm); tag = '%s_%s' % (piece, str(t).replace('/', '_')); fn = 'cells11_%s_%d.pkl' % (tag, pt)
    print(piece, 't', float(t), 'stage 1: leaves', len(leaves), 'open cells', len(op), round(time.time()-T0, 1), 's', flush=True)
    pickle.dump({'t': t, 'piece': piece, 'leaves': [(P.path, r) for P, r in leaves], 'open': [P.path for P in op]}, open('stage1_%s.pkl' % tag, 'wb'))
    if np_ == 0: return
    res = pickle.load(open(fn, 'rb')) if os.path.exists(fn) else {}; reqs = requests(t); L = lins3(t, piece); st = Bd(MASS3, stat8.E6, range(3), 6, t, libS(), 'static')
    for f in glob.glob('cells11_%s_*.pkl' % tag): res.update({k: v for k, v in pickle.load(open(f, 'rb')).items() if k not in res})
    res = {k: v for k, v in res.items() if not (v[0] == 'simple' and v[1] == 'N2d') and not (v[0] == 'reply' and any(x == 'N2d' for _, x in v[3]))}
    libs = [lib12(260), libS()]; order = ['T', 'T2', 'TE']+[k for k in reqs if k not in ('T', 'T2', 'TE')]; stack = [(P, 0) for P in op[pt::np_]]; nw = nl = 0; bad = []; hist = []     # hist: (centre, request) of won cells; the request that won nearest is tried first
    while stack:
        P, dep = stack.pop(0)
        if P.path in res and res[P.path][0] != 'fail': nw += 1; continue
        if time.time()-T0 > mt: bad.append(P); continue
        r = simple(P, st, L); T1 = time.time()
        if r is not None: res[P.path] = ('simple', r); nw += 1; continue
        ok = False; tried = []
        cc = P.F.mean(0)[1:]; near = lambda k: min([float(np.abs(c-cc).max()) for c, kk in hist if kk == k]+[0.2+0.01*order.index(k)])
        m = [(0, 0, 0, 1), (0, 0, 1, 0), (0, 1, 0, 0)]
        fits = lambda A: not any(ev(A[i], v) < 0 or ev(A[i], v) > ev(tuple(Fr(x) for x in m[i]), v) for i in range(3) for v in P.V)
        for k in sorted((k for k in order if fits(reqs[k])), key=near)[:int(a[9]) if len(a) > 9 else 5]:
            A = reqs[k]; q = tryreq(t, P, A, L, secs, tl, libs)
            if q is None: continue
            lv, lf, lo = q[:3]; tried.append((k, len(lv), len(lf)))
            if not lf: res[P.path] = ('reply', k, A, [(Q.path, x) for Q, x in lv]); ok = True; hist.append((cc, k)); break
        if not ok:
            ext = (P.F.max(0)-P.F.min(0)).max()
            if ext > 0.008: stack += [(Q, dep+1) for Q in bis(P)]
            else: bad.append(P)
        else: nw += 1
        print('  ', [round(float(x), 3) for x in cent(P)], 'ext %.3f' % (P.F.max(0)-P.F.min(0)).max(), 'WON '+tried[-1][0] if ok else 'split', tried, round(time.time()-T1), 's', 'todo', len(stack), flush=True)
        pickle.dump(res, open(fn, 'wb')); pickle.dump(list(dict.fromkeys(libs[0]))[:260], open('c11lib_c%d.pkl' % pt, 'wb'))
    print(piece, 'part', pt, 'WON', nw, 'NOT', len(bad), [[round(float(x), 3) for x in cent(P)] for P in bad[:12]], round(time.time()-T0), 's')
if __name__ == '__main__': main()
