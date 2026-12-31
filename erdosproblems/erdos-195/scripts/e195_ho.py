"""Ho's 4AP-free construction (arXiv 2609.12780) on N0, plus an exact 'safety' checker that
also makes sense on Z (2-adic reverse-colex order), used to explore Erdos 195.

lt(m, n): m <| n  iff at the lowest differing bit k, bit k of m is 1.  Works for negative
ints too (Python ints are 2-adic two's complement)."""
import sys
from functools import cmp_to_key

def lt(m, n):
    x = m ^ n
    low = x & -x
    return bool(m & low)

def tri_sorted(vals, reverse=False):
    key = cmp_to_key(lambda a, b: -1 if lt(a, b) else (1 if lt(b, a) else 0))
    return sorted(vals, key=key, reverse=reverse)

# ---------- Ho's Extend on N0 ----------
def extend_N(P, T):
    m = max(P) if P else 0
    if m == 0:
        rest = [t for t in set(T) if t not in P]
        return tri_sorted(list(set(P) | set(rest)), reverse=True)   # 0 first (greatest)
    P0 = [x // 2 for x in P if x % 2 == 0]
    P1 = [x // 2 for x in P if x % 2 == 1]
    T0 = {t // 2 for t in T if t % 2 == 0}
    R0 = extend_N(P0, T0)
    E = [2 * x for x in R0[len(P0):]]
    h = max(E) if E else 0
    T1 = {t // 2 for t in T if t % 2 == 1} | set(range(h))
    R1 = extend_N(P1, T1)
    O = [2 * x + 1 for x in R1[len(P1):]]
    return P + O + E

def ho_prefix(nstages):
    P = []
    for n in range(nstages):
        if n not in P:
            P = extend_N(P, {n})
    return P

# ---------- exact safety check (universe = N0 or Z) ----------
def safe(P, universe_Z):
    pos = {v: i for i, v in enumerate(P)}
    if len(pos) != len(P): return False, 'dup'
    ok = (lambda v: True) if universe_Z else (lambda v: v >= 0)
    n = len(P)
    for i in range(n):
        a = P[i]
        for j in range(i + 1, n):
            b = P[j]
            r = b - a
            c, d = b + r, b + 2 * r
            if not (ok(c) and ok(d)): continue
            ci, di = pos.get(c), pos.get(d)
            if ci is not None and ci > j:
                if di is not None and di > ci: return False, ('in-P', a, b, c, d)
                if di is None: return False, ('3inP', a, b, c, d)
            if ci is None and di is None and lt(c, d):
                return False, ('2inP', a, b, c, d)
    return True, None

if __name__ == '__main__':
    k = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    P = ho_prefix(k)
    print("Ho prefix (N0) length", len(P), "first 16:", P[:16])
    print("safe in N0:", safe(P, False)[0], "| covers 0..k-1:", all(i in P for i in range(k)))
    print("same word as a Z-prefix, safe in Z?", safe(P, True))
