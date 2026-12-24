# Round 14 probe (heuristic): second reply G' after the worst F3_2/3 state on the line, 4 rows.
# python tw14b.py tl nsamp REQ   (REQ = 12 amounts 'b0n,b0g,b1n,b1g,...,b5n,b5g' over (block, not-in-G / in-G), blocks P1,P2,P3,Q1,Q2,Q3)
import sys, itertools, random
import numpy as np
from scipy.optimize import linprog
from win11 import cpd
t, dl = 0.69, 0.42
p, q, r = 0.455, 0.399, 0.398
d = 2-t-2*p
BS = [r, q, p, 1-p-q, 1-p-r, 1-q-r, 5.0]
BAD = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)]
E = [{1, 2, 3}, {0, 2, 4}, {0, 1, 5}]
GM = [0.11, 0.321, 0.0, 0.146, 0.088, 0.203]
GM = [min(GM[b], BS[b]) for b in range(6)]; GM.append(1-sum(GM))
def board(gpm, withG=True):
    atoms = []; m = []
    for b in range(6):
        for ing in (0, 1):
            tot = GM[b] if ing else BS[b]-GM[b]
            for inp in (0, 1):
                mm = gpm[b][ing] if inp else tot-gpm[b][ing]
                atoms.append((b, ing, inp)); m.append(max(mm, 0.0))
    Ed = []
    for i, (b1, g1_, p1_) in enumerate(atoms):
        for j, (b2, g2_, p2_) in enumerate(atoms):
            if j <= i: continue
            if (b1, b2) not in BAD and (b2, b1) not in BAD: continue
            if ((g1_ or g2_) or not withG) and (p1_ or p2_): Ed.append((i, j))
    return m, Ed
def value(m, Ed, s, tl, fl=0.25):
    keep = [i for i in range(len(m)) if m[i] > 1e-9]; idx = {a: k for k, a in enumerate(keep)}
    mm = [m[i] for i in keep]; EE = [(idx[u], idx[v]) for u, v in Ed if u in idx and v in idx]
    w, pat = cpd(mm, EE, range(len(mm)), len(mm), s, tl, 0.8, N=400, floor=fl)
    return w if w is not None else 9
if __name__ == '__main__':
    tl = float(sys.argv[1]); ns = int(sys.argv[2]); req0 = [float(x) for x in sys.argv[3].split(',')]
    req = [[req0[2*b], req0[2*b+1]] for b in range(6)]+[[0, 0]]
    print('request total', round(sum(req0), 4), 'G-only 5 rows', value(*board([[BS[b]-GM[b], GM[b]] for b in range(6)]), 5, tl))
    var = [(b, ing) for b in range(7) for ing in (0, 1)]
    ub = [max((GM[b] if ing else BS[b]-GM[b])-req[b][ing], 0.0) for b, ing in var]; n = len(var)
    tr4 = [np.array([1.0 if b in E[i] else 0.0 for b, ing in var]) for i in range(3)]+[np.array([1.0 if ing else 0.0 for b, ing in var])]
    Ttr = [sum(GM[b] for b in E[i]) for i in range(3)]      # traces of G
    rng = random.Random(1)
    for lab in itertools.product('cd', repeat=4):
        A = []; bb = []
        for i in range(4):
            if lab[i] == 'c': A.append(-tr4[i]); bb.append(-p)
            else: A.append(tr4[i]); bb.append(min(d, dl))
        ok = True
        def miss(cond): return all(ub[k] < 1e-12 for k, (b, ing) in enumerate(var) if cond(b, ing))
        sz = {2: p, 1: q, 0: r}; pr = {2: (0, 1), 1: (0, 2), 0: (1, 2)}
        for l in range(3):     # (E_i,E_j,G') with G' missing P_l
            i, j = pr[l]
            if miss(lambda b, ing: b == l) and sz[l] <= dl and lab[i] == 'd' and lab[j] == 'd': ok = False
        for i in range(3):     # (E_i,G,G') with G' missing G n E_i
            if miss(lambda b, ing: b in E[i] and ing == 1) and Ttr[i] <= dl and lab[i] == 'd' and lab[3] == 'd': ok = False
        # (E_i,E_j,G) is a triple with empty common part iff G misses P_l: here G misses P3 -> (E1,E2,G) with pairs p, T1(G), T2(G)
        # (E1,G,G') etc with E1 n G n G' empty: pairs |E1 n G| (close, 0.467), T1', |G n G'| : no light rule (close pair).
        if miss(lambda b, ing: b == 2) and lab[0] == 'd' and lab[1] == 'd':
            A.append(-(tr4[0]+tr4[1])); bb.append(-(q+r)+1e-9)
        if not ok: continue
        A.append(np.ones(n)); bb.append(1.0); A = np.array(A); bb = np.array(bb)
        vals = []; st = None
        for sm in range(ns):
            cobj = -(np.array([rng.random() for _ in range(n)])+2.0) if sm else -np.ones(n)
            rr = linprog(cobj, A_ub=A, b_ub=bb, bounds=list(zip([0]*n, ub)), method='highs')
            if rr.status != 0: break
            gpm = [[0, 0] for _ in range(7)]
            for k, (b, ing) in enumerate(var): gpm[b][ing] = rr.x[k]
            v4 = value(*board(gpm), 4, tl); st = rr.x
            T = [float(tr4[i] @ st) for i in range(4)]
            for l in range(3):      # derived triple (E_i,E_j,G') if G' misses P_l
                if v4 <= t: break
                if miss(lambda b, ing: b == l):
                    i, j = pr[l]; x, y, z = sz[l], T[i], T[j]
                    m6 = [x, y, z, 1-y-z, 1-x-z, 1-x-y]
                    E6 = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)]
                    v6 = value(m6, E6, 6, tl); v4 = min(v4, v6)
                    if v6 <= t: print('   derived', l, [round(x, 3), round(y, 3), round(z, 3)], v6)
            if v4 > t:              # G' alone, 5 rows
                v5 = value(*board(gpm, withG=False), 5, tl); v4 = min(v4, v5)
                if v5 <= t: print('   G-alone', v5)
            vals.append(v4)
            if v4 > t: break
        if vals: print(''.join(lab), 'worst4', max(vals), 'traces', [round(float(tr4[i] @ st), 3) for i in range(4)], flush=True)
