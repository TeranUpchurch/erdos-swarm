# Round 14 probe (heuristic): two replies G, G' on the rigid line, t = 0.69, p = 0.455, q = r = d = 0.4.
# Blocks 0..6 = P1,P2,P3,Q1,Q2,Q3,OUT.  Atoms = (block, inG, inG').  Live pair: triple-bad block pair with a point in G and a point in G'.
# G (reply to R11_0_1, sum rule): contains P1, |G n E1| = d inside (P2\U) u Q1 (g1 on Q1), c on Q3, rest outside.
# G' request: given as amounts per G-refined atom.  Adversary: G' maximal among states satisfying the gap/Lemma-A rules (given as labels).
# python tw14.py tl nsamp g1 c REQ
import sys, itertools, random
import numpy as np
from scipy.optimize import linprog
from win11 import cpd
t, p, d, dl = 0.69, 0.455, 0.4, 0.42
BS = [0.4, 0.4, 0.455, 0.145, 0.145, 0.2, 3.0]
BAD = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)]
E = [{1, 2, 4}, {0, 2, 3}, {0, 1, 5}]   # blocks of E2? no: E1 = P2,P3,Q1 ; E2 = P1,P3,Q2 ; E3 = P1,P2,Q3
E = [{1, 2, 3}, {0, 2, 4}, {0, 1, 5}]
def gstate(g1, c):
    # G masses per block
    return [0.4, 0.4-g1, 0.0, g1, 0.0, c, 0.2-c]
def board(gm, gpm):
    """gm[b] = |G n block b|, gpm[b][j] = |G' n block b n (G if j else not G)|. returns masses m, edges"""
    atoms = []; m = []
    for b in range(7):
        for ing in (0, 1):
            tot = gm[b] if ing else BS[b]-gm[b]
            for inp in (0, 1):
                mm = gpm[b][ing] if inp else tot-gpm[b][ing]
                if b == 6: continue
                atoms.append((b, ing, inp)); m.append(max(mm, 0.0))
    Ed = []
    for i, (b1, g1_, p1_) in enumerate(atoms):
        for j, (b2, g2_, p2_) in enumerate(atoms):
            if j <= i: continue
            if (b1, b2) not in BAD and (b2, b1) not in BAD: continue
            if (g1_ or g2_) and (p1_ or p2_): Ed.append((i, j))
    return m, Ed, atoms
def value(m, Ed, s, tl):
    # drop zero atoms
    keep = [i for i in range(len(m)) if m[i] > 1e-9]; idx = {a: k for k, a in enumerate(keep)}
    mm = [m[i] for i in keep]; EE = [(idx[u], idx[v]) for u, v in Ed if u in idx and v in idx]
    w, pat = cpd(mm, EE, range(len(mm)), len(mm), s, tl, 0.8, N=400, floor=0.25)
    return w
if __name__ == '__main__':
    tl = float(sys.argv[1]); ns = int(sys.argv[2]); g1 = float(sys.argv[3]); c = float(sys.argv[4]); RQ = sys.argv[5]
    gm = gstate(g1, c)
    # base board with G only (5 rows) for reference
    m, Ed, at = board(gm, [[BS[b]-gm[b], gm[b]] for b in range(7)])
    print('G only, 5 rows:', value(m, Ed, 5, tl))
    # request amounts req[b][ing]
    req = [[0, 0] for _ in range(7)]
    if RQ == 'J':      # all P1 (= G n E2), G n Q1, rest from G n P2
        req[0][1] = 0.4; req[3][1] = g1; req[1][1] = min(0.4-g1, 0.29-g1)
    elif RQ == 'J3':   # all P1, G n Q1, rest from P3
        req[0][1] = 0.4; req[3][1] = g1; req[2][0] = 0.29-g1
    elif RQ == 'K':    # all of G n E1 (0.4) + 0.29 of P1
        req[1][1] = 0.4-g1; req[3][1] = g1; req[0][1] = 0.29
    elif RQ.startswith('M'):   # M_a_b: a of P1, b of P3, rest of G n P2 then G n Q1
        a, b_ = [float(x) for x in RQ.split('_')[1:]]
        req[0][1] = a; req[2][0] = b_; rest = t-a-b_; x = min(rest, 0.4-g1); req[1][1] = x; req[3][1] = min(rest-x, g1)
    tot = sum(sum(r) for r in req); print('request total', round(tot, 4))
    # variables: y[b][ing] = |G' n block b n G-part| ; bounds
    var = [(b, ing) for b in range(7) for ing in (0, 1)]
    ub = []
    for b, ing in var:
        av = (gm[b] if ing else BS[b]-gm[b]) - req[b][ing]
        ub.append(max(av, 0.0))
    n = len(var)
    def tr(i):   # trace on E_i as coefficient vector
        return np.array([1.0 if b in E[i] else 0.0 for b, ing in var])
    trG = np.array([1.0 if ing else 0.0 for b, ing in var])
    rng = random.Random(1); worst = []
    labs = list(itertools.product('cd', repeat=4))   # T1', T2', T3', |G n G'|
    tr4 = [tr(0), tr(1), tr(2), trG]
    for lab in labs:
        A = []; bb = []
        for i in range(4):
            if lab[i] == 'c': A.append(-tr4[i]); bb.append(-p)
            else: A.append(tr4[i]); bb.append(min(d, dl) if i < 3 else dl)
        # Lemma A: light triples. triples among E1,E2,E3,G,G' with G' : (Ei,Ej,G') with empty common part and all pairs <= dl
        # (E_i,E_j,G') common part = G' n P_l ; if req kills all of P_l (ub 0) then common part empty
        ok = True
        Pl = {(0, 1): 2, (0, 2): 1, (1, 2): 0}
        pairsz = {(0, 1): p, (0, 2): d, (1, 2): d}
        for (i, j), l in Pl.items():
            empty = all(ub[k] < 1e-12 for k, (b, ing) in enumerate(var) if b == l)
            if empty and pairsz[(i, j)] <= dl and lab[i] == 'd' and lab[j] == 'd': ok = False
        # (E_i, G, G'): common part = G n G' n E_i
        gtr = [sum(gm[b] for b in E[i]) for i in range(3)]
        for i in range(3):
            empty = all(ub[k] < 1e-12 for k, (b, ing) in enumerate(var) if b in E[i] and ing == 1)
            if empty and gtr[i] <= dl + 1e-12 and lab[i] == 'd' and lab[3] == 'd': ok = False
        # sum rule: G' misses P3 and both distant => T1'+T2' >= 2d
        missP3 = all(ub[k] < 1e-12 for k, (b, ing) in enumerate(var) if b == 2)
        if missP3 and lab[0] == 'd' and lab[1] == 'd':
            A.append(-(tr4[0]+tr4[1])); bb.append(-2*d+1e-9)
        if not ok: continue
        A.append(np.ones(n)); bb.append(1.0)
        A = np.array(A); bb = np.array(bb)
        r0 = linprog(-np.ones(n), A_ub=A, b_ub=bb, bounds=list(zip([0]*n, ub)), method='highs')
        if r0.status != 0: continue
        vals = []
        for sm in range(ns):
            cobj = -(np.array([rng.random() for _ in range(n)])+3.0) if sm else -np.ones(n)
            r = linprog(cobj, A_ub=A, b_ub=bb, bounds=list(zip([0]*n, ub)), method='highs')
            if r.status != 0: continue
            y = r.x; gpm = [[0, 0] for _ in range(7)]
            for k, (b, ing) in enumerate(var): gpm[b][ing] = y[k]
            m, Ed, at = board(gm, gpm)
            v4 = value(m, Ed, 4, tl)
            vals.append(v4 if v4 is not None else 9)
            if v4 is None or v4 > t: break
        w = max(vals) if vals else None
        print(''.join(lab), 'worst 4-row', w, 'traces', [round(float(tr4[i] @ r.x), 3) for i in range(4)], flush=True)
