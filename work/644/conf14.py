# Round 14: the CONFINED GAME at r = 9 (heuristic experiment).  Universe U of mass n (units k).  Adversary = all k-subsets of U.
# Step i: player names S_i (mass <= t); adversary answers E_i inside U \ S_i, i.e. C_i = U \ E_i = S_i + X_i, |X_i| = n-1-|S_i| (its choice).
# Player wins iff the final patterns M(x) = {i : x in C_i} are pairwise intersecting (and nonempty).
# completion(atoms, i): min over plans of the max load of the remaining rows i..8, IGNORING future extras (valid: extras only help).
# Atom = (history bitmask over done members, mass).  Live pair (a,b): histories disjoint (a = b allowed if history empty).
# python conf14.py n t N tl adv   (adv = 'greedy' tries dumps into each atom class and takes the worst completion)
import sys, itertools
from ortools.sat.python import cp_model
def completion(atoms, i, N, tl, cap=None, R=9, minsz=None, need=None):
    """minsz: {atom: least mask size}; need: {atom: bitmask of rows every mask of that atom must contain}"""
    rows = list(range(i, R)); s = len(rows); full = (1 << s)-1
    M = cp_model.CpModel(); x = {}; y = {}
    w = [int(round(m*N)) for h, m in atoms]
    for a, (h, m) in enumerate(atoms):
        if w[a] == 0: continue
        for S in range(0 if h else 1, full+1):
            if minsz and bin(S).count('1') < minsz.get(a, 0): continue
            if need and (S & need.get(a, 0)) != need.get(a, 0): continue
            if cap and a in cap and S & ~cap[a]: continue
            y[a, S] = M.NewBoolVar(''); x[a, S] = M.NewIntVar(0, w[a], ''); M.Add(x[a, S] <= w[a]*y[a, S])
        M.Add(sum(x[a, S] for S in range(0 if h else 1, full+1) if (a, S) in x) == w[a])
    act = [a for a in range(len(atoms)) if w[a]]
    for ia, a in enumerate(act):
        for b in act[ia:]:
            if atoms[a][0] & atoms[b][0]: continue
            for S in range(full+1):
                if (a, S) not in y: continue
                for T in range(full+1):
                    if (b, T) not in y or S & T: continue
                    if a == b and T < S: continue
                    if a == b and S == T: M.Add(y[a, S] == 0)
                    else: M.AddBoolOr([y[a, S].Not(), y[b, T].Not()])
    L = M.NewIntVar(0, 10*N, '')
    for j in range(s): M.Add(sum(x[a, S] for (a, S) in x if S >> j & 1) <= L)
    M.Minimize(L); sv = cp_model.CpSolver(); sv.parameters.max_time_in_seconds = tl; sv.parameters.num_workers = 2
    st = sv.Solve(M)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE): return None, None
    plan = {a: [(S, sv.Value(x[a, S])/N) for S in range(full+1) if (a, S) in x and sv.Value(x[a, S]) > 0] for a in act}
    return sv.Value(L)/N, plan
def step(atoms, i, plan, t, n):
    """player's S_i = points whose planned mask contains row i (row index 0 = member i); returns atoms split into in/out of S_i"""
    out = []
    for a, (h, m) in enumerate(atoms):
        if a not in plan: continue
        inn = sum(mm for S, mm in plan[a] if S & 1)
        out.append((h, inn, m-inn))
    return out
def dumps(split, i, n, t):
    """candidate adversary answers: extras of mass n-1-|S_i| into one 'out' class (or spread proportionally)"""
    sz = sum(inn for h, inn, o in split); ex = n-1-sz; cands = []
    outs = [k for k, (h, inn, o) in enumerate(split) if o > 1e-9]
    opts = [[k] for k in outs]+[outs]
    for opt in opts:
        cap = sum(split[k][2] for k in opt)
        if cap < ex-1e-9: continue
        new = []
        for k, (h, inn, o) in enumerate(split):
            put = ex*o/cap if k in opt else 0.0
            if inn > 1e-9: new.append((h | (1 << i), inn))
            if put > 1e-9: new.append((h | (1 << i), put))
            if o-put > 1e-9: new.append((h, o-put))
        # merge equal histories
        d = {}
        for h, m in new: d[h] = d.get(h, 0)+m
        cands.append((opt, sorted(d.items())))
    return sz, cands
if __name__ == '__main__':
    n, t, N, tl = float(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
    # step 0: S_0 arbitrary of size t: C_0 = n-1 points (history {0}), E_0 = 1 point (history empty)
    atoms = [(1, n-1), (0, 1.0)]
    for i in range(1, 9):
        L, plan = completion(atoms, i, N, tl)
        print('step', i, 'atoms', len(atoms), 'completion value', L, flush=True)
        if L is None: break
        if i == 8: break
        split = step(atoms, i, plan, t, n)
        sz, cands = dumps(split, i, n, t)
        worst = None
        for opt, new in cands:
            v, _ = completion(new, i+1, N, tl)
            print('   dump into', opt, 'value', v, flush=True)
            if v is None: v = 9
            if worst is None or v > worst[0]: worst = (v, new)
        print('  |S_%d| = %.4f, adversary picks value %s' % (i, sz, worst[0]), flush=True)
        atoms = worst[1]
