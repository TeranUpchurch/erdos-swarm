"""Joint SAT: base + first k shells solved together (no greedy commitment), checked with Glucose4."""
import sys, itertools, time
from functools import cmp_to_key
from pysat.solvers import Glucose4
from e195_sat import check_4ap
def run(L1, q, k):
    def shell_of(x):
        a = abs(x)
        if a < L1: return 0
        i, L = 0, L1
        while a >= L: L *= q; i += 1
        return i
    Q = L1 * q**k
    U = list(range(-Q + 1, Q)); n = len(U); idx = {x: i for i, x in enumerate(U)}
    var = {}
    def v(i, j):
        if i < j: return var.setdefault((i, j), len(var) + 1)
        return -var.setdefault((j, i), len(var) + 1)
    def before(u, w):
        su, sw = shell_of(u), shell_of(w)
        if su < sw: return True
        if su > sw: return False
        return v(idx[u], idx[w])
    s = Glucose4()
    # transitivity only within same shell (across shells order is fixed)
    groups = {}
    for x in U: groups.setdefault(shell_of(x), []).append(idx[x])
    for g in groups.values():
        for i, j, kk in itertools.permutations(g, 3):
            if i < kk:
                s.add_clause([-v(i, j), -v(j, kk), v(i, kk)])
                s.add_clause([v(i, j), v(j, kk), -v(i, kk)])
    Uset = set(U); ncl = 0; const_bad = False
    for a in U:
        for b in U:
            if a == b: continue
            r = b - a; c = b + r; d = c + r
            lits = None
            if c in Uset and (d in Uset or abs(d) >= Q):
                lits = [before(a, b), before(b, c), before(c, d) if d in Uset else True]
            elif abs(c) >= Q and abs(d) >= Q and shell_of(d) > shell_of(c):
                lits = [before(a, b)]
            if lits is None: continue
            if False in lits: continue
            cl = [-t for t in lits if t is not True]
            if not cl: const_bad = True; break
            s.add_clause(cl); ncl += 1
        if const_bad: break
    if const_bad: print(f"L1={L1} q={q} k={k}: constant conflict"); return
    t0 = time.time(); ok = s.solve(); dt = time.time() - t0
    print(f"L1={L1} q={q} shells={k} (|x|<{Q}, {n} elems): {'SAT' if ok else 'UNSAT'} in {dt:.1f}s, {len(var)} vars", flush=True)
    if ok:
        model = set(l for l in s.get_model() if l > 0)
        def cmp(x, y):
            sx, sy = shell_of(x), shell_of(y)
            if sx != sy: return -1 if sx < sy else 1
            lit = v(idx[x], idx[y]); val = (lit in model) if lit > 0 else (-lit not in model)
            return -1 if val else 1
        seq = sorted(U, key=cmp_to_key(cmp))
        print("   brute-force 4AP check:", check_4ap(seq))
        print("   ", seq[:40])
    s.delete()
if __name__ == '__main__':
    for cfg in sys.argv[1:]:
        L1, q, k = map(int, cfg.split(','))
        run(L1, q, k)
