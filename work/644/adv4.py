# Round 6: three anchors E1,E2,E3 (no common point) + a fourth member G avoiding a chosen request R (|R| <= t),
# then 5 static rows.  Atoms: 0..5 = P1,P2,P3,Q1,Q2,Q3 outside G, 6..11 = same inside G.
# P1 = E2 cap E3, P2 = E1 cap E3, P3 = E1 cap E2, Q_i private to E_i.
# A pair of atoms is bad iff the union of their membership vectors in (E1,E2,E3,G) is everything.
# Value is monotone in G's masses, so worst replies are maximal vertices of {0<=g<=u, sum g <= 1}.
import itertools, sys, time
from lib import Lib
TYPE = [0b110, 0b101, 0b011, 0b001, 0b010, 0b100]   # bit0=E1, bit1=E2, bit2=E3
def edges12():
    ty = [TYPE[a] for a in range(6)] + [TYPE[a] | 8 for a in range(6)]
    E = []
    for u in range(12):
        for v in range(u+1, 12):
            if ty[u] | ty[v] == 15: E.append((u, v))
    return E
E12 = edges12()
def masses(p):
    return list(p)+[1-p[1]-p[2], 1-p[0]-p[2], 1-p[0]-p[1]]
def vertices(u):
    """maximal vertices of {0<=g<=u, sum g<=1}"""
    n = len(u); out = set()
    if sum(u) <= 1+1e-12: return [tuple(u)]
    for T in range(1 << n):
        s = sum(u[a] for a in range(n) if T >> a & 1)
        if s > 1+1e-12: continue
        for a in range(n):
            if T >> a & 1: continue
            if s+u[a] >= 1-1e-12:
                g = [u[b] if T >> b & 1 else 0.0 for b in range(n)]; g[a] = 1-s
                out.add(tuple(round(x, 12) for x in g))
    return sorted(out)
LIB = None
def lib():
    global LIB
    if LIB is None:
        LIB = Lib(12, E12, 5, 'lib12_r6.pkl'); LIB.newD = []
    return LIB
def value(p, R, t, tl=0.6, verbose=False, stop=True):
    """worst 5-row value over replies to request R (6 amounts). returns (worst, worst reply)"""
    m = masses(p); u = [max(0.0, m[a]-R[a]) for a in range(6)]
    L = lib(); worst = (0, None)
    for g in vertices(u):
        mm = [m[a]-g[a] for a in range(6)] + list(g)
        for a in range(6):          # Q_i with p_i = 0 has no bad pair anyway: handled by edges having zero-mass partner
            pass
        v = L.query(mm, t, tl)[0]
        if v > worst[0]: worst = (v, g)
        if verbose: print('  reply', [round(x, 3) for x in g], round(v, 4))
        if stop and v > t+1e-6: break
    return worst
if __name__ == '__main__':
    t = float(sys.argv[1]); p = tuple(float(x) for x in sys.argv[2].split(','))
    R = [float(x) for x in sys.argv[3].split(',')]
    assert sum(R) <= t+1e-9, sum(R)
    t0 = time.time()
    print(p, R, value(p, R, t, verbose=True, stop=False), round(time.time()-t0, 1))
    lib().save()
