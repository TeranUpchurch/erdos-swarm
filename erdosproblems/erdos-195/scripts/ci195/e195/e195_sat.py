"""Exact SAT solving of the shell-by-shell listing problem for Erdos 195.
Listing = prefix (base shell |x| < L1, then solved shells), shell S_i = {L_i <= |x| < Q}, Q = q L_i.
Variables: before(x,y) for x,y in S.  Clauses: transitivity; no monotone 4AP a<b<c<d with a,b,c placed
by end of shell (d placed or beyond); future-dead: a<b with c=2b-a, d=3b-2a beyond Q and shell(d)>shell(c)."""
import sys, time, itertools
from functools import cmp_to_key
from pysat.solvers import Cadical153

def base_order(L1):
    def lt(m, n):
        x = m ^ n; low = x & -x; return bool(m & low)
    return sorted(range(-L1 + 1, L1), key=cmp_to_key(lambda a, b: -1 if lt(a, b) else 1))

def check_4ap(seq):
    pos = {v: i for i, v in enumerate(seq)}
    for i, a in enumerate(seq):
        for j in range(i + 1, len(seq)):
            b = seq[j]; r = b - a; c = b + r; ci = pos.get(c)
            if ci is not None and ci > j:
                di = pos.get(c + r)
                if di is not None and di > ci: return (a, b, c, c + r)
    return None

def solve_shell(prefix, L, Q, shell_of, tlim=None):
    S = [x for x in range(-Q + 1, Q) if abs(x) >= L]
    idx = {x: i for i, x in enumerate(S)}
    ppos = {v: i for i, v in enumerate(prefix)}
    n = len(S)
    var = {}
    def v(i, j):  # literal for S[i] before S[j]
        if i < j: return var.setdefault((i, j), len(var) + 1)
        return -var.setdefault((j, i), len(var) + 1)
    # before(u, w) -> True / False / literal
    def before(u, w):
        if u in ppos:
            if w in ppos: return ppos[u] < ppos[w]
            return True                          # prefix before shell and future
        if u in idx:
            if w in ppos: return False
            if w in idx: return v(idx[u], idx[w])
            return True                          # shell before future
        # u in future
        if w in ppos or w in idx: return False
        return None                              # both future: undetermined here
    clauses = []
    for i, j in itertools.combinations(range(n), 2):
        v(i, j)
    for i, j, k in itertools.permutations(range(n), 3):
        if i < j < k or True:
            pass
    # transitivity: for each ordered triple (i,j,k) distinct: b(i,j) & b(j,k) -> b(i,k)
    for i in range(n):
        for j in range(n):
            if j == i: continue
            for k in range(n):
                if k == i or k == j: continue
                if i < k:  # avoid duplicates loosely
                    clauses.append([-v(i, j), -v(j, k), v(i, k)])
                    clauses.append([v(i, j), v(j, k), -v(i, k)])
    U = list(prefix) + S
    Uset = set(U)
    bad_const = False
    def add(lits):
        nonlocal bad_const
        cl = []
        for t in lits:            # t is a 'before' value that must NOT all hold
            if t is True: continue
            if t is False: return
            cl.append(-t)
        if not cl: bad_const = True
        else: clauses.append(cl)
    for a in U:
        for b in U:
            if a == b: continue
            r = b - a; c = b + r; d = c + r
            if c in Uset:
                if d in Uset or abs(d) >= Q:
                    add([before(a, b), before(b, c), before(c, d) if d in Uset else True])
            elif abs(c) >= Q and abs(d) >= Q and shell_of(d) > shell_of(c):
                add([before(a, b)])
    if bad_const: return None, 'prefix-conflict'
    s = Cadical153(bootstrap_with=clauses)
    t0 = time.time()
    ok = s.solve()
    dt = time.time() - t0
    if not ok: s.delete(); return None, f'UNSAT ({len(var)} vars, {len(clauses)} clauses, {dt:.1f}s)'
    model = set(l for l in s.get_model() if l > 0)
    s.delete()
    def cmp(x, y):
        i, j = idx[x], idx[y]
        lit = v(i, j)
        val = (lit in model) if lit > 0 else (-lit not in model)
        return -1 if val else 1
    order = sorted(S, key=cmp_to_key(cmp))
    return order, f'SAT ({len(var)} vars, {len(clauses)} clauses, {dt:.1f}s)'

def run(L1, q, nsh):
    def shell_of(x):
        a = abs(x)
        if a < L1: return 0
        i, L = 0, L1
        while a >= L: L *= q; i += 1
        return i
    prefix = base_order(L1)
    L = L1
    out = []
    for i in range(nsh):
        Q = q * L
        order, info = solve_shell(prefix, L, Q, shell_of)
        out.append(f"shell {i} [{L},{Q}): {info}")
        print(out[-1], flush=True)
        if order is None: break
        prefix = prefix + order
        L = Q
    print("listing length", len(prefix), "| brute-force 4AP:", check_4ap(prefix), flush=True)
    return prefix

if __name__ == '__main__':
    run(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]))
