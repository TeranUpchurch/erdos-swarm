# Round 14: local search over the second request G' (12 amounts) at the worst F3_2/3 state; score = max over labels of the sampled worst
# min-board value (tw14b boards).  python tw14s.py seed iters tl ns start(12 comma amounts)
import sys, random, itertools, time
import numpy as np
from scipy.optimize import linprog
import tw14b as W
t = W.t
def evalreq(req0, tl, ns, verbose=False, stop=9.0):
    req = [[req0[2*b], req0[2*b+1]] for b in range(6)]+[[0, 0]]
    var = [(b, ing) for b in range(7) for ing in (0, 1)]
    ub = [max((W.GM[b] if ing else W.BS[b]-W.GM[b])-req[b][ing], 0.0) for b, ing in var]; n = len(var)
    tr4 = [np.array([1.0 if b in W.E[i] else 0.0 for b, ing in var]) for i in range(3)]+[np.array([1.0 if ing else 0.0 for b, ing in var])]
    Ttr = [sum(W.GM[b] for b in W.E[i]) for i in range(3)]
    def miss(cond): return all(ub[k] < 1e-12 for k, (b, ing) in enumerate(var) if cond(b, ing))
    sz = {2: W.p, 1: W.q, 0: W.r}; pr = {2: (0, 1), 1: (0, 2), 0: (1, 2)}
    rng = random.Random(1); worst = 0; out = {}
    for lab in itertools.product('cd', repeat=4):
        A = []; bb = []
        for i in range(4):
            if lab[i] == 'c': A.append(-tr4[i]); bb.append(-W.p)
            else: A.append(tr4[i]); bb.append(min(W.d, W.dl))
        ok = True
        for l in range(3):
            i, j = pr[l]
            if miss(lambda b, ing: b == l) and sz[l] <= W.dl and lab[i] == 'd' and lab[j] == 'd': ok = False
        for i in range(3):
            if miss(lambda b, ing: b in W.E[i] and ing == 1) and Ttr[i] <= W.dl and lab[i] == 'd' and lab[3] == 'd': ok = False
        if miss(lambda b, ing: b == 2) and lab[0] == 'd' and lab[1] == 'd':
            A.append(-(tr4[0]+tr4[1])); bb.append(-(W.q+W.r)+1e-9)
        if not ok: continue
        A.append(np.ones(n)); bb.append(1.0); A = np.array(A); bb = np.array(bb)
        vals = []
        for sm in range(ns):
            cobj = -(np.array([rng.random() for _ in range(n)])+2.0) if sm else -np.ones(n)
            rr = linprog(cobj, A_ub=A, b_ub=bb, bounds=list(zip([0]*n, ub)), method='highs')
            if rr.status != 0: break
            st = rr.x; gpm = [[0, 0] for _ in range(7)]
            for k, (b, ing) in enumerate(var): gpm[b][ing] = st[k]
            T = [float(tr4[i] @ st) for i in range(4)]
            v = 9
            for l in range(3):
                if miss(lambda b, ing: b == l):
                    i, j = pr[l]; x, y, z = sz[l], T[i], T[j]
                    v = min(v, W.value([x, y, z, 1-y-z, 1-x-z, 1-x-y], [(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)], 6, tl))
            if v > t: v = min(v, W.value(*W.board(gpm), 4, tl))
            if v > t: v = min(v, W.value(*W.board(gpm, withG=False), 5, tl))
            vals.append(v)
            if verbose and v > t: print(''.join(lab), v, 'traces', [round(x, 3) for x in T], 'G\' (notG,inG) per block', [[round(a, 3) for a in gpm[b]] for b in range(7)], flush=True)
            if v > t+0.004: break
        if vals:
            out[''.join(lab)] = max(vals); worst = max(worst, max(vals))
            if worst > stop: return worst, out
    return worst, out
if __name__ == '__main__':
    seed = int(sys.argv[1]); its = int(sys.argv[2]); tl = float(sys.argv[3]); ns = int(sys.argv[4]); cur = [float(x) for x in sys.argv[5].split(',')]
    rng = random.Random(seed); cap = [W.BS[b]-W.GM[b] if ing == 0 else W.GM[b] for b in range(6) for ing in (0, 1)]
    best, info = evalreq(cur, tl, ns); print('start', round(best, 4), info, flush=True); T0 = time.time()
    for it in range(its):
        new = list(cur); i, j = rng.sample(range(12), 2); a = rng.choice([0.01, 0.02, 0.04, 0.08])
        a = min(a, new[i], cap[j]-new[j])
        if a <= 1e-9: continue
        new[i] -= a; new[j] += a
        v, inf = evalreq(new, tl, ns, stop=best)
        if v <= best:
            best, cur = v, new; print(it, round(best, 4), ','.join('%.3f' % x for x in cur), inf, round(time.time()-T0), flush=True)
