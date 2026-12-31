"""10-regular case of k(6,3): is there an oriented graph on 30 vertices with no transitive triangle,
no independent 6-set, and out-degree = in-degree = 5 at every vertex?

Normalisation: vertex 0 has N+(0) = {1..5}, N-(0) = {6..10}, non-neighbours I = {11..29}.
N+(0) and N-(0) are independent and every arc between them points N+ -> N- (MOAI Lemma 1).
Every triangle is a directed 3-cycle (no transitive triangle), and e(N+(v), N-(v)) is the number
t(v) of triangles through v.  In the regular case e(I(0)) = 50 + t(0), and MOAI Lemma 2 (IRW 3.3)
gives t(0) <= 17.  Options:
  tmin       vertex 0 has the fewest triangles: t(0) <= t(u) for every u (regular case only).
  split2=F:S:C  like cubes=, but refine each cube by the I-attachment of x1 and x2 (needs lexI).
  stabt      per-cube symmetry breaking: t(x_i) <= t(x_j) for B-stabilizer swaps (guarded, any mode).
  splitk=CODE:K:i:m  solve the K-level refinement subcubes of cube CODE with index = i (mod m).
  solver=X   pysat solver name (default cadical153; e.g. cadical195, kissat404, glucose4).
  arctri     every arc lies in a directed triangle (implied in the regular case).
  aux        add implied counting constraints (Lemma 2 cuts and e(I) = 50 + |B|).
  lexI       order the 19 non-neighbours of 0 lexicographically by their arcs to/from N+ u N-.
  tmin10     (mixed) vertex 0 has the fewest triangles among degree-10 vertices.
  mixed      degrees in {9, 10} with at least one 9 (Schubr's other case); vertex 0 has degree 10.
  B=<hex>    fix the N+ -> N- arc matrix (bit 5*i+j: arc (1+i) -> (6+j)).
  cubes=F:S:C  solve the B matrices on lines S..S+C-1 of file F under assumptions (incremental).
  dump=f     write DIMACS and exit.
  ext=K      (needs B=) catalogue lemma: for X subset of N+ u N- with |X| <= K (K <= 4), if
             e(I u X) = 50+|B| + sum_x (9 - d_B(x)) + e_B(X) is below the minimum arc count of a
             free(5) graph on 19+|X| vertices (68, 77, 88 on 20, 21, 22 vertices; none on 23), then
             I u X has an independent 5-set, which must meet X.  Minimums: MOAI Lemma 3(c) (20),
             Schubr F5_21 (21), Z22 unique (22), KMAX(5) = 22 (23).
Usage: python reg_sat.py "tmin[,B=...][,cubes=...][,dump=f.cnf]"
"""
import itertools, sys, time
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
SOLVER = 'cadical153'

arg = sys.argv[1] if len(sys.argv) > 1 else ''
opts = dict((o.split('=') + [''])[:2] for o in arg.split(',') if o)
N = 30; q = 6
P = list(range(1, 6)); M = list(range(6, 11)); I = list(range(11, 30))
pool = IDPool(); cl = []
TRUE = pool.id('T'); cl.append([TRUE])
fixed = {}
def fix(u, w, val): fixed[(u, w)] = val
for w in range(1, N):
    fix(0, w, w in P); fix(w, 0, w in M)
for x, y in itertools.permutations(P, 2): fix(x, y, False)
for x, y in itertools.permutations(M, 2): fix(x, y, False)
for x in P:
    for y in M: fix(y, x, False)
def a(u, w):
    if (u, w) in fixed: return TRUE if fixed[(u, w)] else -TRUE
    return pool.id(('a', u, w))
def add(c):
    c = [l for l in c if l != -TRUE]
    if TRUE in c: return
    cl.append(c)
for u, w in itertools.combinations(range(N), 2): add([-a(u, w), -a(w, u)])
E = {}
def e(u, w):
    if u > w: u, w = w, u
    if (u, w) not in E:
        x, y = a(u, w), a(w, u)
        if x == TRUE or y == TRUE: E[(u, w)] = TRUE
        elif x == -TRUE and y == -TRUE: E[(u, w)] = -TRUE
        else:
            z = pool.id(('e', u, w)); E[(u, w)] = z
            add([-z, x, y]); add([z, -x]); add([z, -y])
    return E[(u, w)]
for u, v, w in itertools.permutations(range(N), 3): add([-a(u, v), -a(v, w), -a(u, w)])
for S in itertools.combinations(range(N), q):
    add([e(x, y) for x, y in itertools.combinations(S, 2)])
def card(lits, lo, hi):
    lits = [l for l in lits if l != -TRUE]
    t = sum(1 for l in lits if l == TRUE); lits = [l for l in lits if l != TRUE]
    if hi is not None:
        if hi - t < 0: cl.append([]); return
        if len(lits) > hi - t: cl.extend(CardEnc.atmost(lits, hi - t, vpool=pool, encoding=EncType.seqcounter).clauses)
    if lo is not None and lo - t > 0:
        if len(lits) < lo - t: cl.append([]); return
        cl.extend(CardEnc.atleast(lits, lo - t, vpool=pool, encoding=EncType.seqcounter).clauses)
if 'mixed' not in opts:
    for v in range(N):
        card([a(v, w) for w in range(N) if w != v], 5, 5)
        card([a(w, v) for w in range(N) if w != v], 5, 5)
else:
    # mixed case (Schubr): every degree is 9 or 10, at least one vertex has degree 9;
    # vertex 0 has degree 10, so out = in = 5 there (fixed above)
    d9 = []
    for v in range(N):
        card([a(v, w) for w in range(N) if w != v], None, 5)
        card([a(w, v) for w in range(N) if w != v], None, 5)
        dg = [e(v, w) for w in range(N) if w != v]
        card(dg, 9, 10)
        z = pool.id(('d9', v)); d9.append(z)
        free = [l for l in dg if l not in (TRUE, -TRUE)]; nfix = sum(1 for l in dg if l == TRUE)
        def guarded(g, kind, k):
            # clauses of (#free >= k) or (#free <= k), each extended by the guard literal g
            if kind == 'le':
                if k < 0: cl.append([g]); return
                if len(free) <= k: return
                cs = CardEnc.atmost(free, k, vpool=pool, encoding=EncType.seqcounter).clauses
            else:
                if k <= 0: return
                if len(free) < k: cl.append([g]); return
                cs = CardEnc.atleast(free, k, vpool=pool, encoding=EncType.seqcounter).clauses
            for c_ in cs: cl.append([g] + c_)
        guarded(-z, 'le', 9 - nfix)    # z -> deg(v) <= 9
        guarded(z, 'ge', 10 - nfix)    # not z -> deg(v) >= 10
    cl.append(d9)
    cl.append([-d9[0]])   # vertex 0 has degree 10
def tri(u, x, y):
    """literal for the directed triangle u -> x -> y -> u (shared with tri_lits)."""
    l1, l2, l3 = a(u, x), a(x, y), a(y, u)
    if -TRUE in (l1, l2, l3): return -TRUE
    nz = [l for l in (l1, l2, l3) if l != TRUE]
    if not nz: return TRUE
    key = ('tr', u, x, y)
    new = key not in pool.obj2id
    t = pool.id(key)
    if new:
        for l in nz: add([-t, l])
        add([t] + [-l for l in nz])
    return t
def tri_lits(u):
    """literals tr(u,x,y) <-> u -> x -> y -> u, one per ordered pair (x, y)."""
    out = []
    for x, y in itertools.permutations([w for w in range(N) if w != u], 2):
        t = tri(u, x, y)
        if t != -TRUE: out.append(t)
    return out
if 'tmin' in opts:
    assert 'mixed' not in opts, 'tmin is only valid in the regular case'
    # t(0) <= t(u) for every u, as one cardinality constraint: #tri(u) + #(absent N+ -> N- arcs) >= 25
    t0 = [a(x, y) for x in P for y in M]
    for u in range(1, N):
        card(tri_lits(u) + [-l for l in t0], len(t0), None)
if 'tmin10' in opts:
    # mixed case: vertex 0 has the fewest triangles among the degree-10 vertices
    assert 'mixed' in opts
    t0 = [a(x, y) for x in P for y in M]
    for u in range(1, N):
        lits = tri_lits(u) + [-l for l in t0]
        lits = [l for l in lits if l != -TRUE]
        k = len(t0) - sum(1 for l in lits if l == TRUE); lits = [l for l in lits if l != TRUE]
        if k > 0:
            for c_ in CardEnc.atleast(lits, k, vpool=pool, encoding=EncType.seqcounter).clauses:
                cl.append([pool.id(('d9', u))] + c_)
def lex_leq(X, Y, tag):
    """X <=_lex Y for equal-length literal lists (standard prefix-equality encoding)."""
    eqp = None   # literal meaning "prefixes so far are equal"
    for k, (x, y) in enumerate(zip(X, Y)):
        # if prefix equal, then x <= y  (x -> y)
        cl.append(([-eqp] if eqp else []) + [-x, y])
        if k == len(X) - 1: break
        nxt = pool.id(('lexeq', tag, k))
        # nxt -> eqp, nxt -> (x <-> y)
        if eqp: cl.append([-nxt, eqp])
        cl.append([-nxt, -x, y]); cl.append([-nxt, x, -y])
        # eqp & (x <-> y) -> nxt
        cl.append(([-eqp] if eqp else []) + [x, y, nxt])
        cl.append(([-eqp] if eqp else []) + [-x, -y, nxt])
        eqp = nxt
if 'lexI' in opts:
    # the vertices of I are interchangeable: sort them by their attachment to N+ u N-
    Nn = P + M
    def sig(y):
        out = []
        for u in Nn: out += [a(u, y), a(y, u)]
        return out
    for i in range(len(I) - 1):
        X = [l for l in sig(I[i])]; Y = [l for l in sig(I[i + 1])]
        lex_leq(X, Y, ('I', i))
if 'aux' in opts:
    # redundant (implied) counting constraints, regular case:
    # e(N+, I) = e(N-, I) = 45 - |B| (hence >= 28, MOAI Lemma 2), and e(I) = 50 + |B|.
    assert 'mixed' not in opts
    Bl = [a(x, y) for x in P for y in M]
    # each u in N+ (or N-) has 10 - 1 - deg_B(u) neighbours in I, so e(N+, I) = e(N-, I) = 45 - |B|
    card([e(x, y) for x in P for y in I] + Bl, 45, 45)
    card([e(x, y) for x in M for y in I] + Bl, 45, 45)
    eI = [e(x, y) for x, y in itertools.combinations(I, 2)]
    # sum(eI) - sum(B) = 50  <=>  sum(eI) + sum(not B) = 75
    card(eI + [-l for l in Bl], 75, 75)
if 'solver' in opts: SOLVER = opts['solver']
if 'arctri' in opts:
    # regular case: every arc u -> w lies in a directed triangle u -> w -> z -> u
    # (u has a neighbour z in the independent 5-set N+(w); u -> z would give a transitive triangle)
    assert 'mixed' not in opts
    for u, w in itertools.permutations(range(N), 2):
        if a(u, w) == -TRUE: continue
        add([-a(u, w)] + [tri(u, w, z) for z in range(N) if z not in (u, w)])
_PERMS = list(itertools.permutations(range(5)))
def stab_swaps(code):
    """Swaps usable for symmetry breaking in cube `code`: pairs (i, j), i < j, such that some stabilizer
    element (pi, rho) of B (B[pi i][rho j] = B[i][j]) has pi = (i j), giving t(x_i) <= t(x_j); and pairs
    with pi = id, rho = (i j), giving t(y_i) <= t(y_j). Sound as a partial lex-leader on the vector
    (t(1..5), t(6..10)): t is invariant under relabelling, tmin is unaffected, and lexI is restored by re-sorting I."""
    c = int(code, 16)
    Bm = [[(c >> (5 * i + j)) & 1 for j in range(5)] for i in range(5)]
    tp, tm = set(), set()
    for pi in _PERMS:
        for rho in _PERMS:
            if all(Bm[pi[i]][rho[j]] == Bm[i][j] for i in range(5) for j in range(5)):
                mv = [i for i in range(5) if pi[i] != i]
                if len(mv) == 2: tp.add(tuple(mv))
                if not mv:
                    mr = [j for j in range(5) if rho[j] != j]
                    if len(mr) == 2: tm.add(tuple(mr))
    return [(P[i], P[j]) for i, j in sorted(tp)] + [(M[i], M[j]) for i, j in sorted(tm)]
_stab_guard = {}
def stab_guard(code):
    """literal g such that g -> t(u) <= t(w) for every usable swap (u, w) of the cube (clauses added once)."""
    if code in _stab_guard: return _stab_guard[code]
    g = pool.id(('stabg', code)); _stab_guard[code] = g
    for u, w in stab_swaps(code):
        tu = tri_lits(u); tw = tri_lits(w)
        lits = [l for l in tw + [-l for l in tu] if l != -TRUE]
        k = len(tu) - sum(1 for l in lits if l == TRUE); lits = [l for l in lits if l != TRUE]
        if k > 0:
            for c_ in CardEnc.atleast(lits, k, vpool=pool, encoding=EncType.seqcounter).clauses:
                cl.append([-g] + c_)
    return g
def b_assumptions0(code):
    bits = int(code, 16); asm = []
    for i, x in enumerate(P):
        for j, y in enumerate(M):
            l = a(x, y); asm.append(l if (bits >> (5 * i + j)) & 1 else -l)
    return asm
def b_assumptions(code):
    out = b_assumptions0(code)
    if 'stabt' in opts:
        assert 'mixed' not in opts or 'tmin10' in opts
        out = out + [stab_guard(code)]
    return out
if 'B' in opts:
    for l in b_assumptions(opts['B']): cl.append([l])

if 'ext' in opts:
    assert 'B' in opts and 'mixed' not in opts
    K = int(opts['ext'] or 3)
    bits = int(opts['B'], 16)
    Barc = set((x, y) for i, x in enumerate(P) for j, y in enumerate(M) if (bits >> (5 * i + j)) & 1)
    nb = len(Barc)
    dB = {w: sum(1 for (x, y) in Barc if w in (x, y)) for w in P + M}
    MINARCS = {1: 68, 2: 77, 3: 88, 4: 10 ** 9}
    PMadj = lambda u, w: (u, w) in Barc or (w, u) in Barc
    Z = {}
    def zind(S):
        # z -> S independent (pairs inside N+ u N- are checked by the caller)
        S = tuple(sorted(S))
        if S not in Z:
            z = pool.id(('ind', S)); Z[S] = z
            for p, r in itertools.combinations(S, 2):
                if p >= 11 or r >= 11: add([-z, -e(p, r)])
        return Z[S]
    nlem = 0
    for s in range(1, K + 1):
        for X in itertools.combinations(P + M, s):
            eX = sum(1 for p, r in itertools.combinations(X, 2) if PMadj(p, r))
            arcs = 50 + nb + sum(9 - dB[x] for x in X) + eX
            if arcs >= MINARCS[s]: continue
            lits = []
            for r in range(1, s + 1):
                for Xp in itertools.combinations(X, r):
                    if any(PMadj(p, q_) for p, q_ in itertools.combinations(Xp, 2)): continue
                    for J in itertools.combinations(I, 5 - r):
                        lits.append(zind(Xp + J))
            add(lits); nlem += 1
    print('ext lemmas', nlem, 'aux', len(Z), flush=True)
print('vars', pool.top, 'clauses', len(cl), flush=True)
if 'dump' in opts:
    nv = max(max(abs(l) for l in c) for c in cl if c)
    with open(opts['dump'], 'w', newline='\n') as f:
        f.write('p cnf %d %d\n' % (nv, len(cl)))
        for c in cl: f.write(' '.join(map(str, c)) + ' 0\n')
    print('DUMPED'); sys.exit(0)
def write_witness(m):
    arcs = [(u, w) for u in range(N) for w in range(N) if u != w and (a(u, w) == TRUE or a(u, w) in m)]
    with open(opts.get('out', 'witness_30.txt'), 'w') as f:
        f.write('%d %d\n' % (N, len(arcs)))
        for u, w in arcs: f.write('%d %d\n' % (u, w))
    print('WITNESS', len(arcs), 'arcs', flush=True)
def split2(code):
    """Refine a B-cube by the attachment of x1 = 1 and x2 = 2 to I (requires lexI).
    Under lexI the vertices of I are sorted by (a(1,y), a(y,1), a(2,y), a(y,2), ...), so x1's pattern on I
    is forced: first the non-neighbours, then the 4 in-neighbours (y -> 1), then the out-neighbours (1 -> y).
    Inside each of those blocks x2's pattern is sorted the same way, so a 3x3 count matrix (block x type)
    with the right row/column sums determines both rows completely. Returns a list of assumption lists."""
    c = int(code, 16)
    degB = lambda i: sum((c >> (5 * i + j)) & 1 for j in range(5))
    r1, r2 = 5 - degB(0), 5 - degB(1)          # out-neighbours of x1, x2 inside I
    sizes = [19 - 4 - r1, 4, r1]               # x1 blocks: non, in, out
    cols = [19 - 4 - r2, 4, r2]                # x2 totals: non, in, out
    if min(sizes) < 0 or min(cols) < 0: return []
    base = b_assumptions(code)
    pat = {0: (0, 0), 1: (0, 1), 2: (1, 0)}    # type -> (a(x,y), a(y,x))
    def lits(x, y, t):
        o, i_ = pat[t]
        return [a(x, y) if o else -a(x, y), a(y, x) if i_ else -a(y, x)]
    out = []
    def rows(k, rem):
        if k == 3:
            if rem == [0, 0, 0]: yield []
            return
        n = sizes[k]
        for u in range(min(n, rem[0]) + 1):
            for v in range(min(n - u, rem[1]) + 1):
                w = n - u - v
                if w <= rem[2]:
                    for rest in rows(k + 1, [rem[0] - u, rem[1] - v, rem[2] - w]):
                        yield [(u, v, w)] + rest
    for mat in rows(0, cols[:]):
        asm = list(base); pos = 0
        for k in range(3):
            for t2, cnt in enumerate(mat[k]):
                for _ in range(cnt):
                    y = I[pos]; pos += 1
                    asm += lits(1, y, k) + lits(2, y, t2)
        asm = [l for l in asm if l != TRUE]
        if -TRUE in asm: continue
        out.append(asm)
    return out
def splitk(code, K):
    """Refine a B-cube by the I-attachment of x_1..x_K (P = {1..5}), using the lexI order.
    Under lexI the vertices of I are sorted by the pairs (a(x,y), a(y,x)) for x = 1, 2, ..., 10, with
    non-adjacent < in-neighbour < out-neighbour. So, processing x = 1..K in turn, each current block of
    consecutive I-vertices (equal patterns so far) splits into three consecutive sub-blocks (non, in, out)
    for x, and only the sizes need choosing. x has exactly 4 in-neighbours and 5 - deg_B(x) out-neighbours
    in I (regular case). Returns a list of assumption lists, one per complete choice."""
    c = int(code, 16)
    degB = lambda i: sum((c >> (5 * i + j)) & 1 for j in range(5))
    base = b_assumptions(code)
    pat = {0: (0, 0), 1: (0, 1), 2: (1, 0)}
    def lits(x, y, t):
        o, i_ = pat[t]
        return [a(x, y) if o else -a(x, y), a(y, x) if i_ else -a(y, x)]
    res = []
    def comps(sizes, tot):
        # all ways to give each block (u, v, w) with u+v+w = size, column sums = tot
        if not sizes:
            if tot == [0, 0, 0]: yield []
            return
        n = sizes[0]
        for u in range(min(n, tot[0]) + 1):
            for v in range(min(n - u, tot[1]) + 1):
                w = n - u - v
                if w <= tot[2]:
                    for rest in comps(sizes[1:], [tot[0] - u, tot[1] - v, tot[2] - w]):
                        yield [(u, v, w)] + rest
    def rec(xi, blocks, asm):
        # blocks: list of (start, length) over I
        if xi > K:
            res.append(asm); return
        r = 5 - degB(xi - 1)
        tot = [19 - 4 - r, 4, r]
        if min(tot) < 0: return
        for ch in comps([L for _, L in blocks], tot):
            nb = []; na = list(asm)
            for (st, L), (u, v, w) in zip(blocks, ch):
                pos = st
                for t, cnt in enumerate((u, v, w)):
                    for q in range(cnt): na += lits(xi, I[pos + q], t)
                    if cnt: nb.append((pos, cnt))
                    pos += cnt
            na = [l for l in na if l != TRUE]
            if -TRUE in na: continue
            rec(xi + 1, nb, na)
    rec(1, [(0, 19)], list(base))
    return res
if 'splitk' in opts:
    # splitk=CODE:K:i:m  solve the subcubes of CODE (K refinement levels) with index = i mod m
    assert 'lexI' in opts and 'mixed' not in opts, 'splitk relies on lexI and the regular case'
    code, K, ii, mm = opts['splitk'].split(':'); K = int(K); ii = int(ii); mm = int(mm)
    subs = splitk(code, K); t0_ = time.time(); res = 'UNSAT'; n = 0
    print('SUBS', code, K, len(subs), flush=True)
    with Solver(name=SOLVER, bootstrap_with=cl) as s:
        for k, asm in enumerate(subs):
            if k % mm != ii: continue
            t1_ = time.time(); r = s.solve(assumptions=asm); n += 1
            print('SUB', code, K, k, len(subs), 'SAT' if r else 'UNSAT', '%.1fs' % (time.time() - t1_), flush=True)
            if r:
                res = 'SAT'; write_witness(set(l for l in s.get_model() if l > 0)); break
    print('PART', code, K, ii, mm, res, n, '%.1fs' % (time.time() - t0_), flush=True)
    print('DROP', arg, 'RESULT', 'DONE', flush=True); sys.exit(0)
if 'split2' in opts:
    assert 'lexI' in opts and 'mixed' not in opts, 'split2 relies on lexI and the regular case'
    fn, st, cnt = opts['split2'].rsplit(':', 2); st = int(st); cnt = int(cnt)
    codes = [l.strip() for l in open(fn) if l.strip()][st:st + cnt]
    SUBS2 = {c: split2(c) for c in codes}   # before the solver: stabt adds clauses to cl
    with Solver(name=SOLVER, bootstrap_with=cl) as s:
        for c in codes:
            subs = SUBS2[c]; t0_ = time.time(); res = 'UNSAT'
            for k, asm in enumerate(subs):
                t1_ = time.time(); r = s.solve(assumptions=asm)
                print('SUB', c, k, len(subs), 'SAT' if r else 'UNSAT', '%.1fs' % (time.time() - t1_), flush=True)
                if r:
                    res = 'SAT'; write_witness(set(l for l in s.get_model() if l > 0)); break
            print('CUBE', c, res, '%.1fs' % (time.time() - t0_), 'subs', len(subs), flush=True)
            if res == 'SAT': break
    print('DROP', arg, 'RESULT', 'DONE', flush=True); sys.exit(0)
if 'cubes' in opts:
    fn, st, cnt = opts['cubes'].rsplit(':', 2); st = int(st); cnt = int(cnt)
    codes = [l.strip() for l in open(fn) if l.strip()][st:st + cnt]
    ASM = {c: b_assumptions(c) for c in codes}   # before the solver: stabt adds clauses to cl
    with Solver(name=SOLVER, bootstrap_with=cl) as s:
        for c in codes:
            t0_ = time.time(); r = s.solve(assumptions=ASM[c])
            print('CUBE', c, 'SAT' if r else 'UNSAT', '%.1fs' % (time.time() - t0_), flush=True)
            if r:
                write_witness(set(l for l in s.get_model() if l > 0)); break
    print('DROP', arg, 'RESULT', 'DONE', flush=True); sys.exit(0)
with Solver(name=SOLVER, bootstrap_with=cl) as s:
    r = s.solve()
    print('DROP', arg, 'RESULT', 'SAT' if r else 'UNSAT', flush=True)
    if r: write_witness(set(l for l in s.get_model() if l > 0))
