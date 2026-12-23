"""Exact certificate that nu_r <= target.  Usage: nucert.py r p q minsize seconds
Claim checked: every intersecting family H on [r] whose members all have size >= minsize and which
contains A0={0..minsize-1} has a rational fractional cover y (y>=0, y(h)>=1 for h in H), sum y <= p/q.
WLOG H maximal intersecting: up-closed, exactly one of a, complement(a) in H.
Branch: a in H  (removes all subsets of a^c)  /  a^c in H (removes all subsets of a).
Every leaf is verified in exact integer arithmetic; floats only guide the search."""
import sys, time
import numpy as np
from math import lcm
from fractions import Fraction as Fr
from ortools.linear_solver import pywraplp
def solve(mi):            # min sum y, y(h)>=1; returns value, y, dual weights (floats, search guidance only)
    s = pywraplp.Solver.CreateSolver("GLOP")
    y = [s.NumVar(0, s.infinity(), "") for _ in range(r)]
    c = [s.Add(sum(y[i] for i in range(r) if a >> i & 1) >= 1) for a in mi]
    s.Minimize(sum(y))
    if s.Solve() != 0: print("LP failure"); sys.exit(4)
    return s.Objective().Value(), [v.solution_value() for v in y], [k.dual_value() for k in c]
r, p, q, m, T = map(int, sys.argv[1:6])
target = Fr(p, q); full = (1 << r) - 1; t0 = time.time()
sets = np.arange(1, 1 << r)
inc = np.array([[(a >> i) & 1 for i in range(r)] for a in range(1 << r)], dtype=np.int64)
size = inc.sum(1)
def minimal(al):          # minimal members of the allowed list (covers of these cover all supersets)
    out = []
    for a in sorted(al, key=lambda a: size[a]):
        if not any(a & b == b for b in out): out.append(a)
    return out
def exact_ok(y, al):
    for D in (60, 1000, 10**5):
        f = [Fr(max(0.0, v)).limit_denominator(D) for v in y]
        L = 1
        for v in f: L = lcm(L, v.denominator)
        Y = np.array([int(v * L) for v in f], dtype=object)
        mn = min(int(x) for x in inc[al].dot(Y))
        if mn > 0 and Fr(int(sum(Y)), mn) <= target: return True   # y/min is a genuine cover
    return False
start = np.zeros(1 << r, bool); start[sets] = True
start[size < m] = False
A0 = (1 << m) - 1
start[(np.arange(1 << r) & A0) == 0] = False
stack = [start]; nodes = leaves = 0
# optional split into independent parts: argv[6]=part, argv[7]=number of parts (breadth-first to 256 nodes first)
part, parts = (int(sys.argv[6]), int(sys.argv[7])) if len(sys.argv) > 7 else (0, 1)
split = parts == 1
while stack:
    if not split and len(stack) >= 256: stack = stack[part::parts]; split = True
    if not split: stack.append(stack.pop(0))   # process oldest first (deterministic in every part)
    if time.time() - t0 > T: print("TIMEOUT nodes", nodes, "leaves", leaves, "stack", len(stack)); sys.exit(1)
    ok = stack.pop(); nodes += 1
    al = np.nonzero(ok)[0]
    if len(al) == 0: leaves += 1; continue
    mi = minimal(al.tolist())
    val, x, w = solve(mi)
    if val <= float(target) + 1e-7:
        if not exact_ok(x, al): print("CERT FAIL", val, x); sys.exit(2)
        leaves += 1; continue
    sup = [(w[j], int(mi[j])) for j in range(len(mi)) if w[j] > 1e-9]
    best = None
    for i in range(len(sup)):
        for j in range(i):
            if sup[i][1] & sup[j][1] == 0:
                v = min(sup[i][0], sup[j][0])
                if best is None or v > best[0]: best = (v, sup[i][1])
    if best is None: print("COUNTEREXAMPLE: intersecting family with value", val, sup); sys.exit(3)
    a = best[1]; idx = np.arange(1 << r)
    for keep in (a, full ^ a):             # keep in H: remove every set disjoint from keep
        n = ok.copy(); n[(idx & keep) == 0] = False; stack.append(n)
print("CERTIFIED r=%d minsize=%d: value <= %s  nodes %d leaves %d time %.1f" % (r, m, target, nodes, leaves, time.time() - t0))
