"""Local SAT model: claw-free double-critical k=9, 12-regular. x of degree 12, H = complement of
G[N(x)] on 12 vertices. Per edge xy: G-x-y 7-coloured, N(x)-y = 4 doubletons + 3 singletons.
Usage: python sat_k9_reg12.py [drops[+extras]]"""
import itertools, sys
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153
arg = sys.argv[1] if len(sys.argv) > 1 else ''
parts = arg.split('+')
drop = set(x for x in parts[0].split(',') if x)
extra = set(x for x in (parts[1].split(',') if len(parts) > 1 else []) if x)
NV = 12
V = range(NV)
pool = IDPool(); cnf = CNF()
def E(u, v):
    if u > v: u, v = v, u
    return pool.id(('E', u, v))
def card_le(lits, k, guard=None):
    for c in CardEnc.atmost(lits, k, vpool=pool, encoding=EncType.seqcounter).clauses:
        cnf.append(c if guard is None else c + [guard])
def card_ge(lits, k, guard=None):
    for c in CardEnc.atleast(lits, k, vpool=pool, encoding=EncType.seqcounter).clauses:
        cnf.append(c if guard is None else c + [guard])
for a, b, c in itertools.combinations(V, 3): cnf.append([-E(a, b), -E(b, c), -E(a, c)])
# degree indicator literals: DG[v][d] true iff deg_H(v) >= d (d = 1..5)
DG = {}
for v in V:
    nb = [E(v, u) for u in V if u != v]
    card_le(nb, 4)
    for d in range(1, 5):
        t = pool.id(('DG', v, d)); DG[(v, d)] = t
        for c in CardEnc.atleast(nb, d, vpool=pool, encoding=EncType.seqcounter).clauses: cnf.append([-t] + c)
        for c in CardEnc.atmost(nb, d - 1, vpool=pool, encoding=EncType.seqcounter).clauses: cnf.append([t] + c)
    if 'deg1' not in drop:
        for u in V:
            if u != v: cnf.append([-E(v, u)] + [E(v, w) for w in V if w not in (u, v)])
if 'dom' in extra:
    for a in V:
        for b in V:
            if a == b: continue
            ws = [w for w in V if w not in (a, b)]
            aux = [pool.id(('dom', a, b, w)) for w in ws]
            for w, t in zip(ws, aux):
                cnf.append([-t, E(b, w)]); cnf.append([-t, -E(a, w)])
            cnf.append([-E(a, b)] + aux)
if 'pm' not in drop:  # outside edge colouring: perfect matching of H
    MO = {(u, v): pool.id(('MO', u, v)) for u, v in itertools.combinations(V, 2)}
    for (u, v), m in MO.items(): cnf.append([-m, E(u, v)])
    for u in V:
        inc = [MO[(min(u, v), max(u, v))] for v in V if v != u]
        card_le(inc, 1); cnf.append(inc)
if 'sym' not in drop:
    for v in range(NV - 1):
        for d in range(1, 5): cnf.append([-DG[(v + 1, d)], DG[(v, d)]])
def deg_le(v, d):  # literal-set meaning deg(v) <= d  -> returns literal 'not DG[v][d+1]'
    return -DG[(v, d + 1)] if d + 1 <= 4 else None
for y in V:
    R = [u for u in V if u != y]
    M = {(u, v): pool.id(('M', y, u, v)) for u, v in itertools.combinations(R, 2)}
    def Mv(u, v): return M[(min(u, v), max(u, v))]
    for (u, v), m in M.items(): cnf.append([-m, E(u, v)])
    for u in R: card_le([Mv(u, v) for v in R if v != u], 1)
    card_ge(list(M.values()), 4); card_le(list(M.values()), 4)
    S = {u: pool.id(('S', y, u)) for u in R}
    for u in R:
        inc = [Mv(u, v) for v in R if v != u]
        for m in inc: cnf.append([-S[u], -m])
        cnf.append([S[u]] + inc)
    for a in R:
        cnf.append([-E(y, a), -S[a]])
        for b in R:
            if b != a: cnf.append([-E(y, a), -E(y, b), -Mv(a, b)])
    # bad colours: singleton or partner vertex with an H-neighbour singleton
    B = {u: pool.id(('B', y, u)) for u in R}
    for s in R:
        for c in R:
            if c == s: continue
            cnf.append([-S[s], -S[c], -E(s, c), B[s]])
            for a in R:
                if a in (s, c): continue
                cnf.append([-E(y, a), -Mv(a, s), -S[c], -E(s, c), B[s]])
    # #bad <= h = deg(y):  sum B - sum E(y,.) <= 0
    card_le([B[u] for u in R] + [-E(y, u) for u in R], 11)
    # partner lemma when h + d_p + d_a <= 10
    if 'partner' not in drop:
        for a in R:
            for p in R:
                if p == a: continue
                for c in R:
                    if c in (a, p): continue
                    for h in range(1, 5):
                        for dp in range(1, 5):
                            for da in range(1, 5):
                                if h + dp + da > 10: continue
                                cl = [-E(y, a), -Mv(a, p), -S[c], -E(p, c)]
                                for (vv, dd) in ((y, h), (p, dp), (a, da)):
                                    l = deg_le(vv, dd)
                                    if l is not None: cl.append(-l)
                                cnf.append(cl)
with Cadical153(bootstrap_with=cnf.clauses) as s:
    r = s.solve()
    print('DROP', sorted(drop), 'EXTRA', sorted(extra), 'RESULT', 'SAT' if r else 'UNSAT')
    if r:
        m = set(l for l in s.get_model() if l > 0)
        edges = [(u, v) for u, v in itertools.combinations(V, 2) if E(u, v) in m]
        print('H edges', edges)
        print('deg', [sum(1 for e in edges if v in e) for v in V])
