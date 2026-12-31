"""Local SAT model: claw-free double-critical k=9, deg x = 11, neighbours of degree 11 or 12.
H = complement of G[N(x)] on 11 vertices. Usage: python sat_k9_deg11.py [drop1,drop2,...]
Constraint groups: tri C4 deg3 deg1 dom edge match5 iso1 ymatch partner bad sym."""
import itertools, sys
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153
arg = sys.argv[1] if len(sys.argv) > 1 else ''
parts = arg.split('+')
drop = set(x for x in parts[0].split(',') if x)
extra = set(x for x in (parts[1].split(',') if len(parts) > 1 else []) if x)
V = range(11)
pool = IDPool(); cnf = CNF()
def E(u, v):
    if u > v: u, v = v, u
    return pool.id(('E', u, v))
def card_le(lits, k):
    cnf.extend(CardEnc.atmost(lits, k, vpool=pool, encoding=EncType.seqcounter).clauses)
def card_ge(lits, k):
    cnf.extend(CardEnc.atleast(lits, k, vpool=pool, encoding=EncType.seqcounter).clauses)
if 'tri' not in drop:
    for a, b, c in itertools.combinations(V, 3): cnf.append([-E(a, b), -E(b, c), -E(a, c)])
if 'C4' not in drop:
    for a, b, c, d in itertools.permutations(V, 4):
        if a < c and b < d and a < b: cnf.append([-E(a, b), -E(b, c), -E(c, d), -E(d, a)])
for v in V:
    nb = [E(v, u) for u in V if u != v]
    if 'deg3' not in drop: card_le(nb, 3)
    else: card_le(nb, 4)
    if 'deg1' not in drop:
        for u in V:
            if u != v: cnf.append([-E(v, u)] + [E(v, w) for w in V if w not in (u, v)])
if 'dom' not in drop:
    for a in V:
        for b in V:
            if a == b: continue
            ws = [w for w in V if w not in (a, b)]
            aux = [pool.id(('dom', a, b, w)) for w in ws]
            for w, t in zip(ws, aux):
                cnf.append([-t, E(b, w)]); cnf.append([-t, -E(a, w)])
            cnf.append([-E(a, b)] + aux)
if 'edge' not in drop:
    cnf.append([E(u, v) for u, v in itertools.combinations(V, 2)])
if 'match5' not in drop:
    MO = {(u, v): pool.id(('MO', u, v)) for u, v in itertools.combinations(V, 2)}
    for (u, v), m in MO.items(): cnf.append([-m, E(u, v)])
    for u in V: card_le([MO[(min(u, v), max(u, v))] for v in V if v != u], 1)
    card_ge(list(MO.values()), 5)
if 'iso1' not in drop:
    ISO = {v: pool.id(('ISO', v)) for v in V}
    for v in V: cnf.append([ISO[v]] + [E(v, u) for u in V if u != v])
    card_le(list(ISO.values()), 1)
if 'sym' not in drop:
    G3 = {}; P = {}
    for v in V:
        nb = [E(v, u) for u in V if u != v]
        G3[v] = pool.id(('G3', v)); P[v] = pool.id(('P', v))
        cnf.append([-P[v]] + nb)
        for l in nb: cnf.append([P[v], -l])
        for c in CardEnc.atleast(nb, 3, vpool=pool, encoding=EncType.seqcounter).clauses: cnf.append([-G3[v]] + c)
        for c in CardEnc.atmost(nb, 2, vpool=pool, encoding=EncType.seqcounter).clauses: cnf.append([G3[v]] + c)
    for v in range(10):
        cnf.append([-G3[v + 1], G3[v]]); cnf.append([-P[v + 1], P[v]])
GUARD = {}
if 'loc1' in extra or 'loc2' in extra:
    R1 = {v: E(0, v) for v in V if v != 0}
    R2 = {}
    for v in V:
        if v == 0: continue
        t = pool.id(('R2', v)); R2[v] = t
        mids = []
        for u in V:
            if u in (0, v): continue
            m = pool.id(('mid', u, v)); mids.append(m)
            cnf.append([-m, E(0, u)]); cnf.append([-m, E(u, v)])
            cnf.append([m, -E(0, u), -E(u, v)])
        cnf.append([-t, E(0, v)] + mids)
        cnf.append([t, -E(0, v)])
        for m in mids: cnf.append([t, -m])
    for v in V:
        if v == 0: GUARD[v] = None
        else: GUARD[v] = R1[v] if 'loc1' in extra else R2[v]
if 'ymatch' not in drop:
    for y in V:
        g = GUARD.get(y)
        base = len(cnf.clauses)
        D = pool.id(('D12', y))
        R = [u for u in V if u != y]
        M = {(u, v): pool.id(('M', y, u, v)) for u, v in itertools.combinations(R, 2)}
        def Mv(u, v): return M[(min(u, v), max(u, v))]
        for (u, v), m in M.items(): cnf.append([-m, E(u, v)])
        for u in R: card_le([Mv(u, v) for v in R if v != u], 1)
        card_ge(list(M.values()), 3); card_le(list(M.values()), 3)
        S = {u: pool.id(('S', y, u)) for u in R}
        for u in R:
            inc = [Mv(u, v) for v in R if v != u]
            for m in inc: cnf.append([-S[u], -m])
            cnf.append([S[u]] + inc)
        for a in R:
            cnf.append([-E(y, a), -S[a]])
            for b in R:
                if b != a: cnf.append([-E(y, a), -E(y, b), -Mv(a, b)])
        if 'partner' not in drop:
            for a in R:
                for p in R:
                    if p == a: continue
                    for c in R:
                        if c in (a, p): continue
                        cnf.append([-E(y, a), -Mv(a, p), -S[c], -E(p, c)])
        if 'bad' not in drop:
            B = {u: pool.id(('B', y, u)) for u in R}
            for s in R:
                for c in R:
                    if c != s: cnf.append([-S[s], -S[c], -E(s, c), B[s]])
            card_le([B[u] for u in R] + [-E(y, u) for u in R] + [-D], 11)
        if g is not None:
            for i in range(base, len(cnf.clauses)): cnf.clauses[i] = cnf.clauses[i] + [-g]
if 'has3' in extra:
    h3 = [pool.id(('H3', v)) for v in V]
    for v, t in zip(V, h3):
        nb = [E(v, u) for u in V if u != v]
        for c in CardEnc.atleast(nb, 3, vpool=pool, encoding=EncType.seqcounter).clauses: cnf.append([-t] + c)
    cnf.append(h3)
if 'S1neg' in extra:
    # vertex 0 has degree 3 and some H-neighbour a of 0 has an H-neighbour r that is a singleton at y=0
    h3 = [E(0, u) for u in V if u != 0]
    card_ge(h3, 3)
    wit = []
    for a in V:
        for r in V:
            if len({0, a, r}) < 3: continue
            t = pool.id(('S1w', a, r)); wit.append(t)
            cnf.append([-t, E(0, a)]); cnf.append([-t, E(a, r)]); cnf.append([-t, pool.id(('S', 0, r))])
    cnf.append(wit)
if 'conn' in extra:
    # vertices 0..9 non-isolated (with sym this means at most one isolated, vertex 10)
    for v in range(10): cnf.append([E(v, u) for u in V if u != v])
with Cadical153(bootstrap_with=cnf.clauses) as s:
    r = s.solve()
    print('DROP', sorted(drop), 'EXTRA', sorted(extra), 'RESULT', 'SAT' if r else 'UNSAT')
    if r:
        m = set(l for l in s.get_model() if l > 0)
        edges = [(u, v) for u, v in itertools.combinations(V, 2) if E(u, v) in m]
        print('H edges', edges)
        print('deg', [sum(1 for e in edges if v in e) for v in V])
