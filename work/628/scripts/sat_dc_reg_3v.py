"""Three-centre SAT model: claw-free double-critical, chromatic number k, D-regular (D = 2(k-3)).

A vertex x with two neighbours y, z that are NON-adjacent and lie on a 5-cycle of the
non-adjacency graph of N(x): y - z - q0 - q1 - q2 - y (non-edges), with the chords y q0, y q1,
z q1, z q2, q0 q2 present. Model vertices:
  x, y, z;  Q = N(x) - {y, z} split by adjacency to y and z:
    Qb (adjacent to both), Qy (adjacent to z only), Qz (adjacent to y only);
    none is non-adjacent to both, since y, z and such a vertex would be a triangle of
    non-edges in N(x), i.e. a claw at x;
  outside N[x]: Oy (neighbours of y only), Oz (of z only), Ob (of both), |Ob| = t.
Weights: dy = |N(x) - N[y]| = 1 + |Qy|, dz = 1 + |Qz|; |Oy| + t = dy, |Oz| + t = dz.
Both colourings, of G - x - y and of G - x - z, carry the full set of two-vertex constraints
(common colour, colour paths, exact neighbour counts, class equation for the pattern,
Kempe parity, isolated-vertex swaps), and the neighbourhoods of x, y, z carry the per-vertex,
perfect-matching and no-degree-1 constraints.
Usage: python sat_dc_reg_3v.py "k=10,dy=5,dz=5,t=2,pat=Z[,dump=f.cnf]"
"""
import itertools, sys
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153

arg = sys.argv[1] if len(sys.argv) > 1 else 'k=10,dy=5,dz=5,t=2,pat=Z'
opts = dict((o.split('=') + [''])[:2] for o in arg.split(',') if o)
kk = int(opts.get('k', '10')); K = kk - 2
DD = int(opts.get('D', str(2 * (kk - 3))))
MAXH = DD - 1 - (kk - 2)
dy = int(opts['dy']); dz = int(opts['dz']); t = int(opts.get('t', '0'))
pat = opts.get('pat', 'Z')
assert 2 <= dy <= MAXH and 2 <= dz <= MAXH and 0 <= t <= min(dy, dz)

X, Y, Z = 0, 1, 2
nQy, nQz = dy - 1, dz - 1          # Qy: non-neighbours of y (other than z); Qz likewise for z
nQb = DD - 2 - nQy - nQz
assert nQb >= 1, 'q1 must be adjacent to both y and z'
cur = 3
def block(m):
    global cur
    r = list(range(cur, cur + m)); cur += m; return r
Qb = block(nQb); Qy = block(nQy); Qz = block(nQz)
Oy = block(dy - t); Oz = block(dz - t); Ob = block(t)
Q = Qb + Qy + Qz
V = list(range(cur))
NX = [Y, Z] + Q
NY = [X] + Qb + Qz + Oy + Ob
NZ = [X] + Qb + Qy + Oz + Ob
CENTRES = [NX, NY] if 'noz' in opts else [NX, NY, NZ]
assert len(NX) == DD and len(NY) == DD and len(NZ) == DD
# the 5-cycle y - z - q0 - q1 - q2 - y of non-edges: q0 in Qz (adjacent to y, not z),
# q1 in Qb, q2 in Qy (adjacent to z, not y)
q0, q1, q2 = Qz[0], Qb[0], Qy[0]

pool = IDPool(); cl = []
TRUE = pool.id('TRUE'); cl.append([TRUE])
fixed = {}
def fix(u, v, val):
    key = (min(u, v), max(u, v))
    if key in fixed: assert fixed[key] == val, (u, v)
    fixed[key] = val
for u in V:
    if u != X: fix(X, u, u in NX)
for u in V:
    if u not in (X, Y): fix(Y, u, u in NY)
for u in V:
    if u not in (X, Y, Z): fix(Z, u, u in NZ)
fix(Y, Z, False)
# cycle chords / non-edges
fix(Z, q0, False); fix(q0, q1, False); fix(q1, q2, False); fix(q2, Y, False)
fix(Y, q0, True); fix(Y, q1, True); fix(Z, q1, True); fix(Z, q2, True); fix(q0, q2, True)
# cliques forced by claw-freeness: N(x) - N[y] = {z} + Qy is a clique (else claw at x with y),
# likewise {y} + Qz; N(y) - N[x] = Oy + Ob and N(z) - N[x] = Oz + Ob are cliques (claw at y / z)
for P in ([Z] + Qy, [Y] + Qz, Oy + Ob, Oz + Ob):
    for u, v in itertools.combinations(P, 2): fix(u, v, True)

def adj(u, v):
    key = (min(u, v), max(u, v))
    if key in fixed: return TRUE if fixed[key] else -TRUE
    return pool.id(('E',) + key)
def le(lits, k):
    lits = [l for l in lits if l != -TRUE]
    tt = sum(1 for l in lits if l == TRUE); lits = [l for l in lits if l != TRUE]
    if k - tt < 0: cl.append([]); return
    if len(lits) > k - tt: cl.extend(CardEnc.atmost(lits, k - tt, vpool=pool, encoding=EncType.seqcounter).clauses)
def ge(lits, k):
    lits = [l for l in lits if l != -TRUE]
    tt = sum(1 for l in lits if l == TRUE); lits = [l for l in lits if l != TRUE]
    if k - tt <= 0: return
    if len(lits) < k - tt: cl.append([]); return
    cl.extend(CardEnc.atleast(lits, k - tt, vpool=pool, encoding=EncType.seqcounter).clauses)
def eq(lits, k): le(lits, k); ge(lits, k)

# claw-free
for v in V:
    others = [u for u in V if u != v]
    for a, b, c in itertools.combinations(others, 3):
        cl.append([-adj(v, a), -adj(v, b), -adj(v, c), adj(a, b), adj(a, c), adj(b, c)])
# degrees <= D
for v in V:
    le([adj(v, u) for u in V if u != v], DD)
# common neighbours >= k - 2 on every edge at a centre
for N in CENTRES:
    for v in N:
        ge([adj(v, u) for u in N if u != v], kk - 2)
# K_k-free: no (k-1)-clique inside a centre's neighbourhood
if 'noKk' not in opts:
    for N in CENTRES:
        for S in itertools.combinations(N, kk - 2 if 'kk1' in opts else kk - 1):   # kk1: omega <= k-2
            c_ = [-adj(a, b) for a, b in itertools.combinations(S, 2)]
            if TRUE not in c_: cl.append(c_)

def pm_and_deg1(N, tag):
    if 'nopm' not in opts:
        M = {}
        for u, v in itertools.combinations(N, 2):
            m = pool.id(('PM', tag, u, v)); M[(u, v)] = m
            cl.append([-m, -adj(u, v)])
        for u in N:
            inc = [M[(min(u, v), max(u, v))] for v in N if v != u]
            cl.append(inc); le(inc, 1)
    for u in N:
        for v in N:
            if v != u:
                cl.append([adj(u, v)] + [-adj(u, w) for w in N if w not in (u, v)])
for N, tg in ((NX, 'x'), (NY, 'y'), (NZ, 'z')):
    if N in CENTRES: pm_and_deg1(N, tg)
# ymax: y is a vertex of the 5-cycle of largest non-adjacency degree in N(x), z its cycle
# neighbour of larger degree (so dz <= dy, and the other neighbour q2 has degree <= dz)
if 'ymax' in opts:
    for v_, cap_ in ((q0, dy), (q1, dy), (q2, dz)):
        le([-adj(v_, u) for u in NX if u != v_], cap_)
# tmin: among y's two cycle-neighbours of equal non-adjacency degree, z minimises the overlap
# t = |N(z) & (N(y) - N[x])|; N(y) - N[x] = Oy + Ob is in the model, so q2's overlap is visible:
# deg(q2) = dz  ->  |N(q2) & (Oy + Ob)| >= t
if 'tmin' in opts and t > 0:
    tie = pool.id(('tie',))
    hq = [-adj(q2, u) for u in NX if u != q2]
    for c_ in CardEnc.atleast(hq, dz, vpool=pool, encoding=EncType.seqcounter).clauses: cl.append([-tie] + c_)
    for c_ in CardEnc.atmost(hq, dz - 1, vpool=pool, encoding=EncType.seqcounter).clauses: cl.append([tie] + c_)
    for c_ in CardEnc.atleast([adj(q2, o) for o in Oy + Ob], t, vpool=pool, encoding=EncType.seqcounter).clauses: cl.append([-tie] + c_)
# H-degree cap from common neighbours
for N in CENTRES:
    for v in N:
        le([-adj(v, u) for u in N if u != v], MAXH)

HDc = {}
def hdeg_ge(N, v, tt):
    key = ('HD', TAG[id(N)], v, tt)
    if key in HDc: return HDc[key]
    z_ = pool.id(key); HDc[key] = z_
    nb = [-adj(v, u) for u in N if u != v]
    for c_ in CardEnc.atleast(nb, tt, vpool=pool, encoding=EncType.seqcounter).clauses: cl.append([-z_] + c_)
    for c_ in CardEnc.atmost(nb, tt - 1, vpool=pool, encoding=EncType.seqcounter).clauses: cl.append([z_] + c_)
    return z_
TAG = {id(NX): 'x', id(NY): 'y', id(NZ): 'z'}
def per_vertex(N, skip):
    """For y' in N (centre c = the common neighbour of N), a (k-2)-colouring of G - c - y' gives on
    N - y' exactly D-1-K colour pairs (non-edges) and the rest singletons; singletons and one end
    of every pair are adjacent to y'; #bad <= h (cover_of_anticomplete); partner clause
    (partner_lemma with |N(c) & N(y')| = D-1-h)."""
    tag = TAG[id(N)]
    for yy in N:
        if yy in skip: continue
        Rr = [u for u in N if u != yy]
        Mm = {(u, v): pool.id(('pvM', tag, yy, u, v)) for u, v in itertools.combinations(Rr, 2)}
        def Mv(u, v): return Mm[(min(u, v), max(u, v))]
        for (u, v), m in Mm.items(): cl.append([-m, -adj(u, v)])
        for u in Rr: le([Mv(u, v) for v in Rr if v != u], 1)
        eq(list(Mm.values()), DD - 1 - K)
        Sx = {u: pool.id(('pvS', tag, yy, u)) for u in Rr}
        for u in Rr:
            inc = [Mv(u, v) for v in Rr if v != u]
            for m in inc: cl.append([-Sx[u], -m])
            cl.append([Sx[u]] + inc)
        for a in Rr:
            cl.append([adj(yy, a), -Sx[a]])
            for b in Rr:
                if b != a: cl.append([adj(yy, a), adj(yy, b), -Mv(a, b)])
        Bb = {u: pool.id(('pvB', tag, yy, u)) for u in Rr}
        for s_ in Rr:
            for c_ in Rr:
                if c_ == s_: continue
                cl.append([-Sx[s_], -Sx[c_], adj(s_, c_), Bb[s_]])
                for a in Rr:
                    if a in (s_, c_): continue
                    cl.append([adj(yy, a), -Mv(a, s_), -Sx[c_], adj(s_, c_), Bb[s_]])
        le([Bb[u] for u in Rr] + [adj(yy, u) for u in Rr], DD - 1)
        for a in Rr:
            for p in Rr:
                if p == a: continue
                for c_ in Rr:
                    if c_ in (a, p): continue
                    for h in range(1, MAXH + 1):
                        for dp in range(1, MAXH + 1):
                            for da in range(1, MAXH + 1):
                                if h + dp + da > kk + 1: continue
                                cc = [adj(yy, a), -Mv(a, p), -Sx[c_], adj(p, c_)]
                                for (vv, dd) in ((yy, h), (p, dp), (a, da)):
                                    if dd + 1 <= MAXH: cc.append(hdeg_ge(N, vv, dd + 1))
                                cl.append(cc)
if 'nopv' not in opts:
    per_vertex(NX, ()); per_vertex(NY, ()); per_vertex(NZ, ())

def colouring(c, u, Nc, Nu, Aset):
    """(k-2)-colouring of G - c - u (edge cu) on the model, with the two-vertex constraints."""
    R = [v for v in V if v not in (c, u)]
    C = {(v, i): pool.id(('C', c, u, v, i)) for v in R for i in range(K)}
    for v in R:
        cl.append([C[(v, i)] for i in range(K)])
        for i, j in itertools.combinations(range(K), 2): cl.append([-C[(v, i)], -C[(v, j)]])
    for a, b in itertools.combinations(R, 2):
        for i in range(K): cl.append([-adj(a, b), -C[(a, i)], -C[(b, i)]])
    Wc = [v for v in Nc if v in Nu]
    for i in range(K): cl.append([C[(w, i)] for w in Wc])          # common colour
    S_ = [v for v in Nc if v != u]; T_ = [v for v in Nu if v != c]
    for i in range(K):                                              # colour paths c - s - w - u
        for j in range(K):
            if i == j: continue
            aux = []
            for s in S_:
                for w in T_:
                    if s == w: continue
                    tv = pool.id(('P', c, u, i, j, s, w)); aux.append(tv)
                    cl.append([-tv, adj(s, w)]); cl.append([-tv, C[(s, j)]]); cl.append([-tv, C[(w, i)]])
            cl.append(aux)
    # exact neighbour counts per colour (claw-free: at most 2 per class; degree D)
    D1 = {}; D2 = {}
    for v in R:
        for i in range(K):
            D1[(v, i)] = pool.id(('D1', c, u, v, i)); D2[(v, i)] = pool.id(('D2', c, u, v, i))
            cl.append([-D2[(v, i)], D1[(v, i)]]); cl.append([-C[(v, i)], -D1[(v, i)]])
            nb = [w for w in R if w != v]
            for w in nb: cl.append([-adj(v, w), -C[(w, i)], D1[(v, i)]])
            for w1, w2 in itertools.combinations(nb, 2):
                cl.append([-adj(v, w1), -C[(w1, i)], -adj(v, w2), -C[(w2, i)], D2[(v, i)]])
        ncu = (1 if v in Nc else 0) + (1 if v in Nu else 0)
        eq([D1[(v, i)] for i in range(K)] + [D2[(v, i)] for i in range(K)], DD - ncu)
    U = {}
    Rin = [v for v in R if v in Nc or v in Nu]      # deficits vanish off N(c) u N(u)
    for v in Rin:
        for i in range(K):
            for tt, Dt in ((1, D1), (2, D2)):
                u_ = pool.id(('U', c, u, tt, v, i)); U[(tt, v, i)] = u_
                cl.append([-u_, -C[(v, i)]]); cl.append([-u_, -Dt[(v, i)]]); cl.append([u_, C[(v, i)], Dt[(v, i)]])
    for i in range(K):
        if pat == 'Z': e = 0
        elif pat == 'P2': e = 2 - 2 * K if i == 0 else 2
        elif pat == 'P4': e = 4 - 2 * K if i in (0, 1) else 4
        pos = [C[(v, i)] for v in Nc if v != u] + [C[(v, i)] for v in Nu if v != c]
        negU = [-U[(tt, v, i)] for tt in (1, 2) for v in Rin]
        eq(pos + negU, e + len(negU))
    def xor_even(lits):
        acc = lits[0]
        for l in lits[1:]:
            zz = pool.id(('X', acc, l))
            cl.extend([[-zz, acc, l], [-zz, -acc, -l], [zz, -acc, l], [zz, acc, -l]]); acc = zz
        cl.append([-acc])
    for i, j in itertools.combinations(range(K), 2):                # Kempe parity
        lits = []
        for v in Rin:
            for tt in (1, 2):
                a_ = pool.id(('Pj', c, u, tt, v, i, j))
                p1 = pool.id(('Pa', c, u, tt, v, i, j)); p2 = pool.id(('Pb', c, u, tt, v, i, j))
                cl.extend([[-p1, C[(v, i)]], [-p1, U[(tt, v, j)]], [p1, -C[(v, i)], -U[(tt, v, j)]]])
                cl.extend([[-p2, C[(v, j)]], [-p2, U[(tt, v, i)]], [p2, -C[(v, j)], -U[(tt, v, i)]]])
                cl.extend([[-a_, p1, p2], [a_, -p1], [a_, -p2]])
                lits.append(a_)
        xor_even(lits)
        if 'pair' in opts:   # def_j(I_i) - def_i(I_j) = 2(|I_i| - |I_j|)
            sp_ = {'Z': set(), 'P2': {0}, 'P4': {0, 1}}[pat]
            off_ = -2 if (i in sp_ and j not in sp_) else 0
            pa_ = [pool.id(('Pa', c, u, tt, v, i, j)) for v in Rin for tt in (1, 2)]
            pb_ = [pool.id(('Pb', c, u, tt, v, i, j)) for v in Rin for tt in (1, 2)]
            eq(pa_ + [-x_ for x_ in pb_], off_ + len(pb_))
    special = {'Z': set(), 'P2': {0}, 'P4': {0, 1}}[pat]
    for v in R:                                                      # isolated-vertex swaps
        for i in range(K):
            for j in range(K):
                if i == j: continue
                if (i in special) == (j in special):
                    cl.append([-C[(v, i)], D1[(v, j)]])
                for Nset in ([w for w in Nc if w != u], [w for w in Nu if w != c], Wc):
                    if v in Nset:
                        cl.append([-C[(v, i)], D1[(v, j)]] + [C[(w, i)] for w in Nset if w != v])
    if pat == 'Z' and 'nosym' not in opts:                           # colour symmetry (Z only)
        for i_, a_ in enumerate(Aset):
            if i_ < K: cl.append([C[(a_, i_)]])

if 'pin' in opts:
    import json
    for u_, v_, val in json.load(open(opts['pin'])):
        e_ = adj(u_, v_)
        if e_ == TRUE or e_ == -TRUE:
            if (e_ == TRUE) != bool(val): print('PIN CONFLICT', u_, v_, val); cl.append([])
        else: cl.append([e_ if val else -e_])
if 'nocol' not in opts:
    colouring(X, Y, NX, NY, [Z] + Qy)
    if 'onecol' not in opts: colouring(X, Z, NX, NZ, [Y] + Qz)

def colouring_partial(c, u, tag):
    """(k-2)-colouring of G - c - u for an edge cu with c in {x, y, z}: proper on the model, every
    colour on N(c) & N(u), and exact neighbour counts for the centres still present (their whole
    neighbourhood is in the model; claw-free gives <= 2 per colour class, degree D = 2(K-1))."""
    R = [v for v in V if v not in (c, u)]
    Cc = {(v, i): pool.id(('CP', tag, v, i)) for v in R for i in range(K)}
    for v in R:
        cl.append([Cc[(v, i)] for i in range(K)])
        for i, j in itertools.combinations(range(K), 2): cl.append([-Cc[(v, i)], -Cc[(v, j)]])
    for a_, b_ in itertools.combinations(R, 2):
        for i in range(K): cl.append([-adj(a_, b_), -Cc[(a_, i)], -Cc[(b_, i)]])
    Nc = {X: NX, Y: NY, Z: NZ}[c]
    Wl = [w for w in Nc if w != u]
    for i in range(K):   # colour i on a common neighbour of c and u
        cc = []
        for w in Wl:
            t_ = pool.id(('CW', tag, w, i)); cc.append(t_)
            cl.append([-t_, adj(u, w)]); cl.append([-t_, Cc[(w, i)]])
        cl.append(cc)
    for v in (X, Y, Z):
        if v in (c, u): continue
        nb = [w for w in R if w != v]
        Ds = []
        for i in range(K):
            d1 = pool.id(('CD1', tag, v, i)); d2 = pool.id(('CD2', tag, v, i))
            cl.append([-d2, d1]); cl.append([-Cc[(v, i)], -d1])
            ms = []
            for w in nb:
                m_ = pool.id(('CM', tag, v, w, i)); ms.append(m_)
                cl.extend([[-m_, adj(v, w)], [-m_, Cc[(w, i)]], [m_, -adj(v, w), -Cc[(w, i)]]])
            # d1 <-> at least one, d2 <-> at least two, and at most two (claw-free, implied)
            cl.append([-d1] + ms)
            for m_ in ms: cl.append([d1, -m_])
            for m1, m2 in itertools.combinations(ms, 2): cl.append([d2, -m1, -m2])
            for m1, m2 in itertools.combinations(ms, 2):
                pass
            # d2 -> at least two
            for w in ms:
                cl.append([-d2] + [m_ for m_ in ms if m_ != w])
            Ds += [d1, d2]
        # sum of D1 + D2 equals deg(v) minus adjacency to c and u
        eq(Ds + [adj(v, c), adj(v, u)], DD)
if 'allcol' in opts:
    for c in (X, Y, Z):
        Nc = {X: NX, Y: NY, Z: NZ}[c]
        for u in Nc:
            if (c, u) in ((X, Y), (X, Z)) or (u, c) in ((X, Y), (X, Z)): continue
            if u in (X, Y, Z) and u < c: continue
            colouring_partial(c, u, (c, u))
if 'dump' in opts:
    nv = max(abs(l) for c_ in cl for l in c_)
    allc = [[TRUE]]
    for c_ in cl:
        if TRUE in c_: continue
        c2 = sorted(set(l for l in c_ if l != -TRUE))
        if any(-l in c2 for l in c2): continue
        allc.append(c2)
    with open(opts['dump'], 'w', newline='\n') as f_:
        f_.write('p cnf %d %d\n' % (nv, len(allc)))
        for c_ in allc: f_.write(' '.join(map(str, c_)) + ' 0\n')
    print('DUMPED', arg, nv, len(allc)); sys.exit(0)
with Cadical153(bootstrap_with=cl) as s:
    r = s.solve()
    print('DROP', arg, 'RESULT', 'SAT' if r else 'UNSAT')
    if r:
        m = set(l for l in s.get_model() if l > 0)
        print('layout', dict(Qb=Qb, Qy=Qy, Qz=Qz, Oy=Oy, Oz=Oz, Ob=Ob))
        print('nonedges', [(a, b) for a, b in itertools.combinations(V, 2)
                           if not (adj(a, b) == TRUE or adj(a, b) in m)])
