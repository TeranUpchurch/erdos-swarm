# adv4 with the GLOBAL constraints on the reply G at a minimal window pair (round 6).
# Profile p = (p1,p2,p3) masses of P1=E2^E3, P2=E1^E3, P3=E1^E2.  p0 = least intersection in (t/2, b]; d = distant bound
# (2-t-2p0 if p0 >= lam, else t/2).  Every pair of members meets in <= d or >= p0 (values in (d,p0) impossible).
# G's traces: T1 = g(P2)+g(P3)+g(Q1), T2 = g(P1)+g(P3)+g(Q2), T3 = g(P1)+g(P2)+g(Q3).
# Cases: for each anchor, G distant (T_i <= d) or close (T_i >= p0).  A case is EXCLUDED if G is distant from two anchors
# E_i,E_j that are distant from each other and g(E_i^E_j) = 0 is forced (request contains it): light triple, Theorem C.
# usage: python adv4c.py t p1,p2,p3 p0 r0,...,r5
import sys, itertools, time
import numpy as np
from adv4 import E12, masses
from ex4 import solve
IN = [[1, 2, 3], [0, 2, 4], [0, 1, 5]]      # atoms (0..5) lying in E1, E2, E3
PAIR = {(0, 1): 2, (0, 2): 1, (1, 2): 0}    # E_i^E_j = P_l atom index
def case_vertices(u, rows, rhs):
    """vertices of {0<=g<=u, sum g<=1, rows.g <= rhs}"""
    A = [np.eye(6)[a]*-1 for a in range(6)] + [np.eye(6)[a] for a in range(6)] + [np.ones(6)] + list(rows)
    b = [0.0]*6 + list(u) + [1.0] + list(rhs)
    A = np.array(A); b = np.array(b); out = set()
    for S in itertools.combinations(range(len(A)), 6):
        M = A[list(S)]
        if abs(np.linalg.det(M)) < 1e-9: continue
        g = np.linalg.solve(M, b[list(S)])
        if np.all(A @ g <= b+1e-9): out.add(tuple(np.round(g, 9)))
    return sorted(out)
def maximal(vs):
    return [g for g in vs if not any(all(h[a] >= g[a]-1e-12 for a in range(6)) and any(h[a] > g[a]+1e-9 for a in range(6)) for h in vs)]
def replies(p, R, t, p0, d):
    m = masses(p); u = [max(0.0, m[a]-R[a]) for a in range(6)]
    anchors_dist = {(i, j): p[PAIR[(i, j)]] <= d+1e-9 for (i, j) in PAIR}
    allv = []
    for cl in itertools.product([0, 1], repeat=3):          # 1 = close
        bad = False
        for (i, j), l in PAIR.items():
            if anchors_dist[(i, j)] and not cl[i] and not cl[j] and u[l] < 1e-12: bad = True
        if bad: continue
        rows, rhs = [], []
        for i in range(3):
            v = np.zeros(6); v[IN[i]] = 1
            if cl[i]: rows.append(-v); rhs.append(-p0)
            else: rows.append(v); rhs.append(d)
        vs = case_vertices(u, rows, rhs)
        allv += [(cl, g) for g in vs]
    return allv
def worst(p, R, t, p0, d, lev, tl=2.0, verbose=False):
    m = masses(p); vs = replies(p, R, t, p0, d)
    # keep maximal within each case
    out = 0; wg = None
    bycase = {}
    for cl, g in vs: bycase.setdefault(cl, []).append(g)
    for cl, gs in bycase.items():
        for g in maximal(gs):
            mm = [m[a]-g[a] for a in range(6)] + list(g)
            v = solve(mm, E12, 5, tl=tl, target=lev)[0]
            if verbose: print('  case', cl, [round(x, 3) for x in g], v)
            if v is None:
                return 9, (cl, g)
    return lev, None
if __name__ == '__main__':
    t = float(sys.argv[1]); p = tuple(float(x) for x in sys.argv[2].split(',')); p0 = float(sys.argv[3])
    R = [float(x) for x in sys.argv[4].split(',')]
    lam = (2-t)/3; d = 2-t-2*p0 if p0 >= lam else t/2
    print('d', d, worst(p, R, t, p0, d, t, verbose=True))
