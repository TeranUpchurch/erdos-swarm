"""Joint lazy-transitivity SAT over the base and the first k shells (|x| < L1*q^k), cross-shell order fixed by magnitude."""
import sys, time
from pysat.solvers import Cadical153 as Glucose4
from e195_sat import check_4ap

def run(L1, q, k, tlim):
    def sh(x):
        a = abs(x)
        if a < L1: return 0
        i, L = 0, L1
        while a >= L: L *= q; i += 1
        return i
    Q = L1 * q**k
    U = list(range(-Q + 1, Q)); Uset = set(U)
    groups = {}
    for x in U: groups.setdefault(sh(x), []).append(x)
    var = {}
    def v(x, y):
        if x < y: return var.setdefault((x, y), len(var) + 1)
        return -var.setdefault((y, x), len(var) + 1)
    def before(u, w):
        su, sw = sh(u), sh(w)
        if su != sw: return su < sw
        return v(u, w)
    s = Glucose4()
    for g in groups.values():
        for i in range(len(g)):
            for j in range(i + 1, len(g)): v(g[i], g[j])
    ncl = 0
    for a in U:
        for b in U:
            if a == b: continue
            r = b - a; c = b + r; d = c + r
            if c in Uset and (d in Uset or abs(d) >= Q):
                lits = [before(a, b), before(b, c), before(c, d) if d in Uset else True]
            elif abs(c) >= Q and abs(d) >= Q and sh(d) > sh(c):
                lits = [before(a, b)]
            else: continue
            if False in lits: continue
            cl = [-t for t in lits if t is not True]
            if not cl: print("constant conflict"); return None
            s.add_clause(cl); ncl += 1
    t0 = time.time(); rounds = 0; added = 0
    while True:
        rounds += 1
        if not s.solve():
            print(f"L1={L1} q={q} k={k} (|x|<{Q}): UNSAT after {rounds} rounds, +{added} trans, {time.time()-t0:.1f}s", flush=True)
            return None
        mset = set(l for l in s.get_model() if l > 0)
        def b(x, y):
            lit = v(x, y); return (lit in mset) if lit > 0 else (-lit not in mset)
        new = 0; orders = {}
        for key, g in groups.items():
            wins = {x: sum(1 for y in g if y != x and b(x, y)) for x in g}
            o = sorted(g, key=lambda x: -wins[x]); orders[key] = o
            for xi in range(len(o)):
                for yi in range(xi + 1, len(o)):
                    x, y = o[xi], o[yi]
                    if not b(x, y):
                        cnt = 0
                        for z in g:
                            if cnt >= 20: break
                            if z != x and z != y and b(x, z) and b(z, y):
                                s.add_clause([-v(x, z), -v(z, y), -v(y, x)]); new += 1; cnt += 1
        added += new
        if new == 0:
            seq = [x for key in sorted(orders) for x in orders[key]]
            print(f"L1={L1} q={q} k={k} (|x|<{Q}): SAT after {rounds} rounds, +{added} trans, {time.time()-t0:.1f}s; brute 4AP: {check_4ap(seq)}", flush=True)
            open(f"e195_joint_L{L1}_q{q}_k{k}.txt", "w").write(" ".join(map(str, seq)))
            return seq
        if time.time() - t0 > tlim:
            print(f"L1={L1} q={q} k={k}: TIMEOUT after {rounds} rounds", flush=True); return None

if __name__ == '__main__':
    for cfg in sys.argv[2:]:
        L1, q, k = map(int, cfg.split(','))
        run(L1, q, k, float(sys.argv[1]))
