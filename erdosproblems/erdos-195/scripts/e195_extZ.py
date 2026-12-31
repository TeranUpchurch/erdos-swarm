"""Ho-style recursive Extend on Z with an empirical repair loop for the circular pattern.
x -> x >> 1 (floor halving); fixed points 0 and -1 form the base."""
import sys
from e195_ho import lt, tri_sorted, safe

STATS = {'repairs': 0, 'basefail': 0, 'maxval': 0}

def base(P, T):
    S = list(dict.fromkeys(P + [t for t in T if t not in P]))
    rest = [x for x in S if x not in P]
    for cand in (tri_sorted(S, reverse=True), P + tri_sorted(rest, reverse=True), P + tri_sorted(rest)):
        if cand[:len(P)] == P and safe(cand, True)[0]:
            return cand
    STATS['basefail'] += 1
    return None

def extend_Z(P, T, W=2, depth=0, maxrep=8):
    if depth > 60: return None
    if all(x in (0, -1) for x in P):
        return base(P, T)
    P0 = [x >> 1 for x in P if x % 2 == 0]
    P1 = [x >> 1 for x in P if x % 2 == 1]
    T0 = {t >> 1 for t in T if t % 2 == 0}
    R0 = extend_Z(P0, T0, W, depth + 1)
    if R0 is None: return None
    E = [2 * x for x in R0[len(P0):]]
    H = max([abs(v) for v in P + E] + [1])
    Pod = [x for x in P if x % 2]; Pev = [x for x in P if x % 2 == 0]
    need = set()
    for c in E:                       # fixable patterns: d = 2c-b (b in P odd), (3c-a)/2, c=2b-a
        for b in Pod: need.add(2 * c - b)
        for a in Pev:
            if (a + c) % 4 == 2: need.add((3 * c - a) // 2)
        for a in Pod: need.add(2 * c - a)
    need |= {y for y in range(-W * H - 1, W * H + 2) if y % 2}
    for rep in range(maxrep):
        T1 = {t >> 1 for t in T if t % 2 == 1} | {y >> 1 for y in need if y % 2}
        R1 = extend_Z(P1, T1, W, depth + 1)
        if R1 is None: return None
        O = [2 * x + 1 for x in R1[len(P1):]]
        Q = P + O + E
        ok, why = safe(Q, True)
        if ok:
            STATS['maxval'] = max(STATS['maxval'], max(abs(v) for v in Q))
            return Q
        STATS['repairs'] += 1
        kind = why[0]
        new = {v for v in why[1:] if v % 2 and v not in Q}
        if not new:          # violation not of the repairable (odd-missing) kind
            STATS.setdefault('unrepairable', []).append((depth, why))
            return None
        need |= new
    STATS.setdefault('gaveup', []).append(depth)
    return None

if __name__ == '__main__':
    N = int(sys.argv[1]); W = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    P = []
    order = [0] + [v for k in range(1, N + 1) for v in (-k, k)]
    for t in order:
        if t in P: continue
        Q = extend_Z(P, {t}, W)
        if Q is None:
            print(f"FAILED to add {t}; placed {len(P)}; stats", {k: (v if not isinstance(v, list) else v[:5]) for k, v in STATS.items()})
            break
        P = Q
    else:
        print(f"SUCCESS: safe Z-prefix covering [-{N},{N}], length {len(P)}, max|v| {max(map(abs,P))}, repairs {STATS['repairs']}")
    print(" prefix:", P[:24])
