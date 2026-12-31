"""Universe-shifting idea for Erdos 195.  U_j = [-2^j, inf) ~ N0 via x -> x + 2^j; Ho-safety there.
Experiment: build Ho-safe words in U_j covering [-2^(j-1), 2^(j-1)], then test whether they are still
safe in U_{j+1}, and whether Ho's Extend in U_{j+1} can then add the new negatives."""
import sys
from e195_ho import extend_N, safe

def safe_in(P, j):
    sh = 1 << j
    if any(x < -sh for x in P): return False, 'out of universe'
    return safe([x + sh for x in P], False)

def extend_in(P, T, j):
    sh = 1 << j
    Q = extend_N([x + sh for x in P], {t + sh for t in T})
    return [x - sh for x in Q]

if __name__ == '__main__':
    J = int(sys.argv[1])
    P = []
    for j in range(1, J + 1):
        ok, why = safe_in(P, j)
        print(f"j={j}: word len {len(P)} safe in U_{j}? {ok} {'' if ok else why}")
        if not ok:
            break
        R = 1 << (j - 1)
        targets = [v for v in range(-R, R + 1) if v not in P]
        for t in sorted(targets, key=abs):
            if t in P: continue
            P = extend_in(P, {t}, j)
        print(f"     after extending in U_{j}: len {len(P)}, covers [-{R},{R}], max {max(P)}, min {min(P)}")
