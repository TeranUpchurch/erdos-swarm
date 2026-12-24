# Round 12: INDEPENDENT checker for piece B with gap-rule replies (file cert12_P_B_<t>.pkl written by asm12.py).
# usage: python verify12.py tnum tden [part nparts]       (leaves are checked in parts; coverage of the whole tree is checked in every part)
# Imports nothing from the search code; primitives (exact double description, pattern check, linear tests) come from verify11.py.
import sys, pickle, time, itertools
ARG12 = sys.argv[:]; sys.argv = ['verify11.py', ARG12[1], ARG12[2]]
from verify11 import *
part, nparts = (int(ARG12[3]), int(ARG12[4])) if len(ARG12) > 4 else (0, 1)
ATOM = [F(0, 0, 0, 1), F(0, 0, 1, 0), F(0, 1, 0, 0), F(1, -1, -1, 0), F(1, -1, 0, -1), F(1, 0, -1, -1)]      # |P1|=r |P2|=q |P3|=p |Q1| |Q2| |Q3|
MEM = {0: (1, 2, 3), 1: (0, 2, 4), 2: (0, 1, 5)}            # atoms of E1, E2, E3
CNT = {'gapcells': 0, 'cases': 0, 'empty': 0}
def lincomb(fs): return tuple(sum(Fr(c)*f[i] for c, f in fs) for i in range(len(fs[0][1])))
def gap_leaf(cell, req, trees, lin):
    """Every member G avoiding the request falls into a listed case; each case polytope is covered by a tree of valid tests."""
    A, FO = req; A = [tuple(Fr(x) for x in f) for f in A]; CNT['gapcells'] += 1
    assert lincomb([(1, f) for f in A]) == (t, 0, 0, 0), 'request size'
    for v in cell.V:
        assert all(0 <= ev(A[i], v) <= ev(ATOM[i], v) for i in range(6)), 'request does not fit'
        for h in FO: assert sum(ev(ATOM[i], v)-ev(A[i], v) for i in MEM[h]) <= v[0], 'trace not forced below p'
    act = [i for i in range(6) if A[i] != ATOM[i]]; n = 3+len(act)
    def unit(j, c=1): x = [Fr(0)]*(n+1); x[j] = Fr(c); return tuple(x)
    one = unit(0); up = lambda f: tuple(Fr(x) for x in f)+(Fr(0),)*(n-3); mass = [up(f) for f in ATOM]
    left = [unit(4+act.index(i)) if i in act else tuple([Fr(0)]*(n+1)) for i in range(6)]        # |G n atom|
    tr = [lincomb([(1, left[i]) for i in MEM[h]]) for h in range(3)]; full = [i for i in range(3) if i not in act]
    box = []
    for i in range(3):
        x = list(unit(i+1)); x[0] = -min(v[i] for v in cell.V); y = list(unit(i+1, -1)); y[0] = max(v[i] for v in cell.V); box += [tuple(x), tuple(y)]
    for j in range(4, n+1): y = list(unit(j, -1)); y[0] = Fr(1); box += [unit(j), tuple(y)]
    base = [up(c) for c in cell.C]+mass[3:]+[lincomb([(1, mass[i]), (-1, up(A[i])), (-1, left[i])]) for i in act]+[lincomb([(1, one)]+[(-1, x) for x in left])]
    cap1 = up((2-t, -2, 0, 0)); cap2 = lincomb([(DL, one)]); p = mass[2]; q = mass[1]; dif = lambda f, g: lincomb([(1, f), (-1, g)])
    atoms = left[:3]+[dif(mass[i], left[i]) for i in range(3)]+left[3:]+[dif(mass[i], left[i]) for i in (3, 4, 5)]
    pairof = {0: (1, 2), 1: (0, 2), 2: (0, 1)}; der = {i: (mass[i], tr[pairof[i][0]], tr[pairof[i][1]]) for i in full}; seen = set(); okp = set()
    for lab in itertools.product((True, False), repeat=3):            # True = close (trace >= p)
        name = ''.join('c' if x else 'd' for x in lab)
        if any(lab[h] for h in FO): continue                          # trace < p forced
        if any(i in full and not lab[pairof[i][0]] and not lab[pairof[i][1]] for i in (0, 1)): continue      # light triple (E_j,E_l,G)
        cs = []
        for h in range(3): cs += [dif(tr[h], p)] if lab[h] else [dif(cap1, tr[h]), dif(cap2, tr[h])]
        subs = [(name, cs)]
        if 2 in full and not lab[0] and not lab[1]: subs = [(name+str(h+1), cs+[dif(tr[h], q)]) for h in (0, 1)]        # extremality
        for nm, c in subs:
            R = build(box, base+c); seen.add(nm); CNT['cases'] += 1
            if R is None: CNT['empty'] += 1; continue
            assert trees.get(nm), ('case without tree', nm)
            def visit(X, test):
                STAT['n'] += len(X.V)
                if isinstance(test, str):
                    kn, i = test.split('@'); i = int(i)-1; assert i in full; fs = lin[kn][0]; assert lin[kn][1] is None
                    for v in X.V:
                        z = tuple(ev(f, v) for f in der[i]); assert all(ev(f, z) >= 0 for f in fs), 'K test fails'
                    STAT['lin'] += 1; return
                b, pat = test
                if b == 0: E, at, s = E12, atoms, 5; STAT['main'] += 1
                else:
                    x, y, z = der[full[b-1]]; E, s = E6, 6; STAT['static'] += 1
                    at = [x, y, z, lincomb([(1, one), (-1, y), (-1, z)]), lincomb([(1, one), (-1, x), (-1, z)]), lincomb([(1, one), (-1, x), (-1, y)])]
                if (b > 0, pat) not in okp: pat_valid(pat, E, len(at), s); okp.add((b > 0, pat))
                for v in X.V: assert load_ok(pat, [ev(f, v) for f in at], s), ('pattern fails', nm, [float(x) for x in v])
            walk(R, trees[nm], visit)
def main():
    D = pickle.load(open('cert12_P_B_%d_%d.pkl' % (t.numerator, t.denominator), 'rb')); assert D['t'] == t; T0 = time.time()
    root = v10.prof_root('B'); lin = lin_tests('B'); lin.pop('N2d'); used = set(); k = {'S': 0, 'lin': 0, 'gap': 0, 'skipped': 0}; idx = [0]
    def visit(X, test):
        idx[0] += 1
        if idx[0] % nparts != part: k['skipped'] += 1; return
        STAT['n'] += len(X.V)
        if isinstance(test, str):
            fs, rep = lin[test]; assert all(ev(f, v) >= 0 for f in fs for v in X.V); k['lin'] += 1
            if rep: used.add(test)
        elif test[0] == 'S':
            pat_valid(test[1], E6, 6, 6); k['S'] += 1
            for p, q, r in X.V: assert load_ok(test[1], [r, q, p, 1-p-q, 1-p-r, 1-q-r], 6)
        else: assert test[0] == 'gap'; k['gap'] += 1; gap_leaf(X, test[1], test[2], lin)
    walk(build(root[:6], root[6:]), D['leaves'], visit)
    for test in ('M1', 'N1'):          # {piece B and test conditions} lies inside the profile constraints of the lemma's root
        rn = lin[test][1][2:]; n, cs, _, _, pos = v10.rep_root(rn); cell = build(root[:6], root[6:]+list(lin[test][0])); inv = {st: pr for pr, st in enumerate(pos) if st is not None}
        if cell is None: continue
        for c in cs:
            if any(c[1+i] != 0 for i in range(n) if i not in inv): continue
            f = [c[0], Fr(0), Fr(0), Fr(0)]
            for st, pr in inv.items(): f[1+pr] += c[1+st]
            assert all(ev(f, v) >= 0 for v in cell.V), ('profile outside the root of', test)
    print('P_B (gap) part', part, 'of', nparts, 'OK at t =', t, k, 'lemmas used', sorted(used), CNT, STAT, round(time.time()-T0), 's', flush=True)
if __name__ == '__main__': main()
