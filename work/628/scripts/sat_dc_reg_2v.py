"""Two-vertex SAT model: claw-free double-critical k=9, 12-regular, adjacent x, y.
Model vertices: x, y, W = N(x) & N(y) (11-d), A = N(x) - N[y] (d), B = N(y) - N[x] (d).
Constraints: claw-free on the model, model degrees <= 12, |N(v) & N(x)| >= 7 for v in N(x)
(same for y), H_x and H_y have a perfect matching and no degree-1 vertex, and a 7-colouring of
G - x - y on W+A+B satisfying the KPT common-colour lemma and the Rolek-Song colour-path lemma
(for all colours i != j: a path x - s - w - y, col s = j, col w = i).
Optional global class-count constraint (pat=Z|P2|P4): every vertex off N[x] u N[y] has exactly 2
neighbours in each other colour class (claw-free + 12-regular), so 14|I_i| = 2(n-2) + d_i(x) +
d_i(y) - Def_i, hence e_i = d_i(x)+d_i(y)-Def_i are congruent mod 14 with sum 0: patterns
Z (all 0), P2 (six 2, colour 0 = -12), P4 (five 4, colours 0,1 = -10).
Usage: python sat_k9_reg12_2v.py "d=3[,opt...]"   opts: noK9, nopm, nodeg1, nopath, pat=..., odd=L, cube=i/m, cubeAB, cap=c, nosym"""
import itertools, sys
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153
arg = sys.argv[1] if len(sys.argv) > 1 else 'd=3'
opts = dict((o.split('=') + [''])[:2] for o in arg.split(',') if o)
d = int(opts.get('d', '3'))
kk = int(opts.get('k', '9'))          # chromatic number
K = kk - 2                              # colours of G - x - y
DD = int(opts.get('D', str(2 * (kk - 3))))  # regular degree (exactly-2 rule needs D = 2(K-1))
MAXH = DD - 1 - (kk - 2)                # max non-adjacency degree (common nbrs >= k-2)
X, Y = 0, 1
W = list(range(2, 2 + DD - 1 - d))
A = list(range(2 + DD - 1 - d, 2 + DD - 1))
B = list(range(2 + DD - 1, 2 + DD - 1 + d))
V = [X, Y] + W + A + B
NX = [Y] + W + A
NY = [X] + W + B
pool = IDPool(); cl = []
fixed = {}
for v in W + A: fixed[(X, v)] = True
for v in B: fixed[(X, v)] = False
fixed[(X, Y)] = True
# A and B are cliques: x, y and two non-adjacent vertices of A would be a claw at x (same for B at y)
for P in (A, B):
    for u, v in itertools.combinations(P, 2): fixed[(u, v)] = True
for v in W + B: fixed[(Y, v)] = True
for v in A: fixed[(Y, v)] = False
# odd=L: G is not quasi-line (the quasi-line case is the separate option bip), so some
# vertex x has a non-bipartite non-adjacency graph on N(x); take a shortest odd cycle C there (it is
# induced, length L in {5,7,9,11}) and y on C. Then C = y, A[0], W[0], ..., W[L-4], A[1], since the
# non-neighbours of y in N(x) are exactly A and an induced cycle meets them only next to y.
if 'odd' in opts:
    L_ = int(opts['odd'])
    assert L_ % 2 == 1 and 5 <= L_ <= DD - 1 and d >= 2 and L_ - 3 <= len(W)
    Ccyc = [Y, A[0]] + W[:L_ - 3] + [A[1]]
    for i_, u_ in enumerate(Ccyc):
        for j_ in range(i_ + 1, L_):
            v_ = Ccyc[j_]
            consec = (j_ - i_ == 1) or (i_ == 0 and j_ == L_ - 1)
            key_ = (min(u_, v_), max(u_, v_))
            if key_ in fixed:
                assert fixed[key_] == (not consec), (u_, v_)
            else:
                fixed[key_] = not consec
TRUE = pool.id('TRUE'); cl.append([TRUE])
def adj(u, v):
    if u > v: u, v = v, u
    if (u, v) in fixed: return TRUE if fixed[(u, v)] else -TRUE
    return pool.id(('E', u, v))
def le(lits, k):
    lits = [l for l in lits if l != -TRUE]
    t = sum(1 for l in lits if l == TRUE); lits = [l for l in lits if l != TRUE]
    if k - t < 0: cl.append([]); return
    if len(lits) > k - t: cl.extend(CardEnc.atmost(lits, k - t, vpool=pool, encoding=EncType.seqcounter).clauses)
def ge(lits, k):
    lits = [l for l in lits if l != -TRUE]
    t = sum(1 for l in lits if l == TRUE); lits = [l for l in lits if l != TRUE]
    if k - t <= 0: return
    cl.extend(CardEnc.atleast(lits, k - t, vpool=pool, encoding=EncType.seqcounter).clauses)
# claw-free
for v in V:
    others = [u for u in V if u != v]
    for a, b, c in itertools.combinations(others, 3):
        cl.append([-adj(v, a), -adj(v, b), -adj(v, c), adj(a, b), adj(a, c), adj(b, c)])
# degrees <= 12 inside the model
for v in W + A + B:
    le([adj(v, u) for u in V if u != v], DD)
# common neighbours >= 7
for v in NX:
    ge([adj(v, u) for u in NX if u != v], kk - 2)
for v in NY:
    ge([adj(v, u) for u in NY if u != v], kk - 2)
# ymax: y is chosen as a vertex of C of largest degree in the non-adjacency graph of N(x)
if 'odd' in opts and 'ymax' in opts:
    for c_ in Ccyc[1:]:
        le([-adj(c_, u) for u in NX if u != c_], d)
# K9-free in the model
if 'noK9' not in opts:
    for S in itertools.combinations(V, kk - 1 if 'kk1' in opts else kk):   # kk1: omega <= k-2 (double_critical_cliqueFree_pred)
        cl.append([-adj(a, b) for a, b in itertools.combinations(S, 2)])
def pm_and_deg1(N):
    if 'nopm' not in opts:
        M = {}
        for u, v in itertools.combinations(N, 2):
            m = pool.id(('PM', N[0], u, v)); M[(u, v)] = m
            cl.append([-m, -adj(u, v)])
        for u in N:
            inc = [M[(min(u, v), max(u, v))] for v in N if v != u]
            cl.append(inc); le(inc, 1)
    if 'nodeg1' not in opts:
        for u in N:
            for v in N:
                if v != u:
                    cl.append([adj(u, v)] + [-adj(u, w) for w in N if w not in (u, v)])
pm_and_deg1(NX); pm_and_deg1(NY)
# global H-degree caps learned from earlier runs: d=4 UNSAT in every pattern, d=3 UNSAT in P2,
# P4 UNSAT; so in world Z all H-degrees <= 3, in world P2 all H-degrees <= 2 (opt cap=..)
if 'cap' in opts:
    capv = int(opts['cap'])
    for N in (NX, NY):
        for v in N:
            le([-adj(v, u) for u in N if u != v], capv)
# per-vertex colourings (single-vertex model) for H_x and H_y: for every y' in N(x) other than y
# (resp. x' in N(y) other than x), a 7-colouring of G - x - y' gives on N(x) - y' four doubletons
# (H_x-edges) and three singletons; H_x-neighbours of y' are paired; #bad colours <= deg_H(y');
# partner lemma when h + d_p + d_a <= 10.
def Hx(c, u, v): return -adj(u, v)
def hdeg_ge(N, v, t):  # literal list meaning deg_H(v) >= t via aux
    key = ('HD', N[0], v, t)
    if key in HDc: return HDc[key]
    z = pool.id(key); HDc[key] = z
    nb = [-adj(v, u) for u in N if u != v]
    for c_ in CardEnc.atleast(nb, t, vpool=pool, encoding=EncType.seqcounter).clauses: cl.append([-z] + c_)
    for c_ in CardEnc.atmost(nb, t - 1, vpool=pool, encoding=EncType.seqcounter).clauses: cl.append([z] + c_)
    return z
HDc = {}
def per_vertex(N, skip):
    if 'nopv' in opts: return
    for yy in N:
        if yy == skip: continue
        Rr = [u for u in N if u != yy]
        Mm = {(u, v): pool.id(('pvM', N[0], yy, u, v)) for u, v in itertools.combinations(Rr, 2)}
        def Mv(u, v): return Mm[(min(u, v), max(u, v))]
        for (u, v), m in Mm.items(): cl.append([-m, -adj(u, v)])
        for u in Rr: le([Mv(u, v) for v in Rr if v != u], 1)
        eq_ = list(Mm.values()); le(eq_, DD - 1 - K); ge(eq_, DD - 1 - K)
        Sx = {u: pool.id(('pvS', N[0], yy, u)) for u in Rr}
        for u in Rr:
            inc = [Mv(u, v) for v in Rr if v != u]
            for m in inc: cl.append([-Sx[u], -m])
            cl.append([Sx[u]] + inc)
        for a in Rr:
            cl.append([adj(yy, a), -Sx[a]])
            for b in Rr:
                if b != a: cl.append([adj(yy, a), adj(yy, b), -Mv(a, b)])
        if 'nobad' not in opts:
            Bb = {u: pool.id(('pvB', N[0], yy, u)) for u in Rr}
            for s_ in Rr:
                for c_ in Rr:
                    if c_ == s_: continue
                    cl.append([-Sx[s_], -Sx[c_], adj(s_, c_), Bb[s_]])
                    for a in Rr:
                        if a in (s_, c_): continue
                        cl.append([adj(yy, a), -Mv(a, s_), -Sx[c_], adj(s_, c_), Bb[s_]])
            le([Bb[u] for u in Rr] + [adj(yy, u) for u in Rr], DD - 1)
        if 'nopartner' in opts: continue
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
per_vertex(NX, Y); per_vertex(NY, X)
# oddmin (with odd=L): choose x minimising the odd girth of the non-adjacency graph over all vertices,
# so neither N(x) nor N(y) (both fully modelled) has an induced odd antihole cycle shorter than L:
# every 5-cycle (and 7-cycle when L >= 9) of non-edges inside N(x) or N(y) is forbidden.
if 'odd' in opts and 'oddmin' in opts:
    def forbid_cycles(N, m):
        seen = set()
        for tup in itertools.permutations(N, m):
            if tup[0] != min(tup) or tup[1] > tup[-1]: continue
            cl.append([adj(tup[i_], tup[(i_ + 1) % m]) for i_ in range(m)])
    for m_ in (5, 7):
        if m_ < int(opts['odd']):
            forbid_cycles(NX, m_); forbid_cycles(NY, m_)
# bip: the complementary quasi-line case - every non-adjacency graph on a neighbourhood is bipartite;
# require 2-colourings of the non-adjacency graphs on N(x) and N(y).
def eq(lits, k):
    le(lits, k); ge(lits, k)
if 'bip' in opts:
    for N_ in (NX, NY):
        Pc = {v: pool.id(('bip', N_[0], v)) for v in N_}
        for u, v in itertools.combinations(N_, 2):
            cl.append([adj(u, v), Pc[u], Pc[v]]); cl.append([adj(u, v), -Pc[u], -Pc[v]])
        # bipx=s: the side of the bipartition of N(x) containing y has exactly s vertices (each side is a
        # clique of G, so s and 12 - s are at most 7 by K9-freeness: s in {5, 6, 7})
        if 'bipx' in opts and N_ is NX:
            cl.append([Pc[Y]])
            eq([Pc[v] for v in N_], int(opts['bipx']))
# colouring of G - x - y
R = W + A + B
C = {(v, i): pool.id(('C', v, i)) for v in R for i in range(K)}
for v in R:
    cl.append([C[(v, i)] for i in range(K)])
    for i, j in itertools.combinations(range(K), 2): cl.append([-C[(v, i)], -C[(v, j)]])
for u, v in itertools.combinations(R, 2):
    for i in range(K): cl.append([-adj(u, v), -C[(u, i)], -C[(v, i)]])
for i in range(K): cl.append([C[(w, i)] for w in W])
# symmetry: fix colour of W[0] = 0 (only without a pattern, which breaks colour symmetry)
if 'pat' not in opts: cl.append([C[(W[0], 0)]])
def eq(lits, k):
    le(lits, k); ge(lits, k)
# colour symmetry breaking for pattern Z (fully colour-symmetric): A is a clique, so its colours
# are distinct and may be taken as 0..d-1; colours >= d are then relabelled in order of first
# appearance along B, so b_j uses a colour <= d + j.
if opts.get('pat') == 'Z' and 'nosym' not in opts:
    for i_, a_ in enumerate(A): cl.append([C[(a_, i_)]])
    for j_, b_ in enumerate(B):
        for c_ in range(d + j_ + 1, K): cl.append([-C[(b_, c_)]])
if 'pat' in opts:
    pat = opts['pat']
    NXy = W + A; NYx = W + B
    D1 = {}; D2 = {}
    for v in R:
        for i in range(K):
            D1[(v, i)] = pool.id(('D1', v, i)); D2[(v, i)] = pool.id(('D2', v, i))
            cl.append([-D2[(v, i)], D1[(v, i)]])
            cl.append([-C[(v, i)], -D1[(v, i)]])
            nb = [u for u in R if u != v]
            # model neighbours of colour i force D1 / D2
            for u in nb:
                cl.append([-adj(v, u), -C[(u, i)], D1[(v, i)]])
            for u, w in itertools.combinations(nb, 2):
                cl.append([-adj(v, u), -C[(u, i)], -adj(v, w), -C[(w, i)], D2[(v, i)]])
        nxy = (1 if v in NX else 0) + (1 if v in NY else 0)
        eq([D1[(v, i)] for i in range(K)] + [D2[(v, i)] for i in range(K)], DD - nxy)
    U = {}
    for v in R:
        for i in range(K):
            for t, Dt in ((1, D1), (2, D2)):
                u_ = pool.id(('U', t, v, i)); U[(t, v, i)] = u_
                # u_ <-> (not C) and (not Dt)
                cl.append([-u_, -C[(v, i)]]); cl.append([-u_, -Dt[(v, i)]])
                cl.append([u_, C[(v, i)], Dt[(v, i)]])
    for i in range(K):
        if pat == 'Z': e = 0
        elif pat == 'P2': e = 2 - 2 * K if i == 0 else 2
        elif pat == 'P4': e = 4 - 2 * K if i in (0, 1) else 4
        pos = [C[(v, i)] for v in NXy] + [C[(v, i)] for v in NYx]
        negU = [-U[(t, v, i)] for t in (1, 2) for v in R]
        # count(pos) - count(U) = e  <=>  count(pos) + count(not U) = e + |U|
        eq(pos + negU, e + len(negU))
    # Kempe graph B_ij has max degree 2, so its total deficit (= 2 * #path components) is even
    def xor_even(lits):
        acc = lits[0]
        for l in lits[1:]:
            z = pool.id(('X', acc, l))
            cl.extend([[-z, acc, l], [-z, -acc, -l], [z, -acc, l], [z, acc, -l]])
            acc = z
        cl.append([-acc])
    # Kempe swap of an isolated vertex of B_ij is another valid colouring: it moves one vertex
    # between classes i, j, shifting e_i, e_j by -+14, which must again fit a pattern. So in Z no
    # B_ij has an isolated vertex; in P2 only B_0j may; in P4 only mixed pairs (one of 0, 1).
    if 'noiso' not in opts:
        special = {'Z': set(), 'P2': {0}, 'P4': {0, 1}}[pat]
        for v in R:
            for i in range(K):
                for j in range(K):
                    if i == j: continue
                    mixed = (i in special) != (j in special)
                    if not mixed:
                        cl.append([-C[(v, i)], D1[(v, j)]])
    # the swapped colouring must still give x, y every colour and W every colour
    if 'noiso2' not in opts:
        for v in R:
            for i in range(K):
                for j in range(K):
                    if i == j: continue
                    for Nset in (W + A, W + B, W):
                        if v in Nset:
                            cl.append([-C[(v, i)], D1[(v, j)]] + [C[(u, i)] for u in Nset if u != v])
    if 'noparity' not in opts:
        for i, j in itertools.combinations(range(K), 2):
            lits = []
            for v in R:
                # v of colour i contributes def_j(v); v of colour j contributes def_i(v)
                for t in (1, 2):
                    a_ = pool.id(('Pj', t, v, i, j))
                    # a_ <-> (C(v,i) and U(t,v,j)) or (C(v,j) and U(t,v,i))
                    p1 = pool.id(('Pa', t, v, i, j)); p2 = pool.id(('Pb', t, v, i, j))
                    cl.extend([[-p1, C[(v, i)]], [-p1, U[(t, v, j)]], [p1, -C[(v, i)], -U[(t, v, j)]]])
                    cl.extend([[-p2, C[(v, j)]], [-p2, U[(t, v, i)]], [p2, -C[(v, j)], -U[(t, v, i)]]])
                    cl.extend([[-a_, p1, p2], [a_, -p1], [a_, -p2]])
                    lits.append(a_)
            xor_even(lits)
            # pair: e(I_i, I_j) counted from both sides gives def_j(I_i) - def_i(I_j) = 2(|I_i| - |I_j|)
            if 'pair' in opts:
                sp_ = {'Z': set(), 'P2': {0}, 'P4': {0, 1}}[pat]
                off_ = -2 if (i in sp_ and j not in sp_) else 0
                pa_ = [pool.id(('Pa', t, v, i, j)) for v in R for t in (1, 2)]
                pb_ = [pool.id(('Pb', t, v, i, j)) for v in R for t in (1, 2)]
                eq(pa_ + [-x_ for x_ in pb_], off_ + len(pb_))
if 'nopath' not in opts:
    S_ = W + A; T_ = W + B
    for i in range(K):
        for j in range(K):
            if i == j: continue
            aux = []
            for s in S_:
                for w in T_:
                    if s == w: continue
                    t = pool.id(('P', i, j, s, w)); aux.append(t)
                    cl.append([-t, adj(s, w)]); cl.append([-t, C[(s, j)]]); cl.append([-t, C[(w, i)]])
            cl.append(aux)
# cube splitting: cube=i/m fixes the first log2(m) free adjacency bits among A u B pairs
assum = []
if 'cube' in opts:
    ci, cm = map(int, opts['cube'].split('/'))
    bits = cm.bit_length() - 1
    AB = A + B
    pairs = [adj(u, v) for u, v in itertools.combinations(AB, 2) if abs(adj(u, v)) != TRUE][:bits]
    if 'cubeAB' in opts:  # cube on the A-B cross edges instead (the only free A u B pairs once A, B are cliques)
        pairs = [adj(a, b) for a in A for b in B][:bits]
    for b, lit in enumerate(pairs):
        assum.append(lit if (ci >> b) & 1 else -lit)
# dump=path: write the instance (assumptions as unit clauses) in DIMACS for an external DRAT-checked run
if 'dump' in opts:
    nv = max(abs(l) for c_ in cl for l in c_)
    allc = [[TRUE]]
    for c_ in cl + [[a_] for a_ in assum]:  # simplify the constant TRUE away, dedupe, drop tautologies
        if TRUE in c_: continue
        c2 = sorted(set(l for l in c_ if l != -TRUE))
        if any(-l in c2 for l in c2): continue
        allc.append(c2)
    with open(opts['dump'], 'w', newline='\n') as f_:
        f_.write('p cnf %d %d\n' % (nv, len(allc)))
        for c_ in allc: f_.write(' '.join(map(str, c_)) + ' 0\n')
    print('DUMPED', arg, nv, len(allc)); sys.exit(0)
with Cadical153(bootstrap_with=cl) as s:
    r = s.solve(assumptions=assum)
    print('DROP', arg, 'RESULT', 'SAT' if r else 'UNSAT')
    if r:
        m = set(l for l in s.get_model() if l > 0)
        E = [(u, v) for u, v in itertools.combinations(V, 2) if adj(u, v) in m or adj(u, v) == TRUE]
        print('H edges', 'W', W, 'A', A, 'B', B)
        print('nonedges', [(u, v) for u, v in itertools.combinations(V, 2) if (u, v) not in E])
        print('col', {v: i for v in R for i in range(K) if C[(v, i)] in m})
