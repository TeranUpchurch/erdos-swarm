"""Shell-by-shell SAT with LAZY transitivity (CEGAR): add 3-cycle-breaking clauses only when the
model's tournament has cycles.  Prefix fixed from earlier shells (greedy), base order free (solved with shell 0)."""
import sys, time
from functools import cmp_to_key
from pysat.solvers import Glucose4
from e195_sat import check_4ap

def solve_shell(prefix, S, Q, shell_of, tlim):
    ppos = {v: i for i, v in enumerate(prefix)}
    idx = {x: i for i, x in enumerate(S)}
    var = {}
    def v(i, j):
        if i < j: return var.setdefault((i, j), len(var) + 1)
        return -var.setdefault((j, i), len(var) + 1)
    def before(u, w):
        if u in ppos: return ppos[u] < ppos[w] if w in ppos else True
        if u in idx:
            if w in ppos: return False
            return v(idx[u], idx[w]) if w in idx else True
        return False if (w in ppos or w in idx) else None
    s = Glucose4()
    U = list(prefix) + S; Uset = set(U)
    for i in range(len(S)):
        for j in range(i + 1, len(S)): v(i, j)
    for a in U:
        for b in U:
            if a == b: continue
            r = b - a; c = b + r; d = c + r
            if c in Uset and (d in Uset or abs(d) >= Q):
                lits = [before(a, b), before(b, c), before(c, d) if d in Uset else True]
            elif abs(c) >= Q and abs(d) >= Q and shell_of(d) > shell_of(c):
                lits = [before(a, b)]
            else: continue
            if False in lits: continue
            cl = [-t for t in lits if t is not True]
            if not cl: s.delete(); return None, 'constant conflict (prefix forces violation)'
            s.add_clause(cl)
    t0 = time.time(); rounds = 0; added = 0
    n = len(S)
    while True:
        rounds += 1
        if not s.solve():
            s.delete(); return None, f'UNSAT after {rounds} rounds (+{added} trans clauses, {time.time()-t0:.1f}s)'
        model = s.get_model(); mset = set(l for l in model if l > 0)
        def b(i, j):
            lit = v(i, j); return (lit in mset) if lit > 0 else (-lit not in mset)
        # find violated transitivity triples: in a tournament, acyclic iff no 3-cycle
        wins = [sum(1 for j in range(n) if j != i and b(i, j)) for i in range(n)]
        order = sorted(range(n), key=lambda i: -wins[i])
        new = 0
        for x in range(n):
            for y in range(x + 1, n):
                i, j = order[x], order[y]
                if not b(i, j):         # back edge j->i; find k closing a 3-cycle i->k->j
                    for k in range(n):
                        if k != i and k != j and b(i, k) and b(k, j):
                            s.add_clause([-v(i, k), -v(k, j), -v(j, i)]); new += 1; break
            if new > 4000: break
        added += new
        if new == 0:
            seq = [S[i] for i in order]
            s.delete(); return seq, f'SAT after {rounds} rounds (+{added} trans clauses, {time.time()-t0:.1f}s)'
        if time.time() - t0 > tlim:
            s.delete(); return None, f'TIMEOUT after {rounds} rounds'

def run(L1, q, nsh, tlim, base=None):
    def shell_of(x):
        a = abs(x)
        if a < L1: return 0
        i, L = 0, L1
        while a >= L: L *= q; i += 1
        return i
    from e195_sat import base_order
    prefix = base if base is not None else base_order(L1)
    L = L1
    for i in range(nsh):
        Q = q * L
        S = [x for x in range(-Q + 1, Q) if abs(x) >= L]
        order, info = solve_shell(prefix, S, Q, shell_of, tlim)
        print(f"shell {i} [{L},{Q}) size {len(S)}: {info}", flush=True)
        if order is None: return prefix, False
        prefix = prefix + order
        print("   brute 4AP check so far:", check_4ap(prefix), flush=True)
        L = Q
    return prefix, True

if __name__ == '__main__':
    L1, q, nsh, tl = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
    base = [1, -1, 0] if len(sys.argv) > 5 and sys.argv[5] == 'b' else None
    seq, ok = run(L1, q, nsh, tl, base)
    open(f"e195_listing_L{L1}_q{q}.txt", "w").write(" ".join(map(str, seq)))
    print("saved listing of length", len(seq))
