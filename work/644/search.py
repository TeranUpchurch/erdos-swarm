"""Symmetric (equal block, permutation-closed) non-threshold profile families: look for c>3/4, r=7.
Filter: constant 7-tuples + Fano force n <= 7/4 * min_p max_v p_v.  Survivors go to the exact MILP."""
import sys, time, random, itertools
from prof import nstar, orbit
def cost(P, n):
    d = len(P[0]); best = 9.0
    lev = [sorted({0.0} | {max(0, n - p[v]) for p in P if p[v] > 0}) for v in range(d)]
    # s = 0 kills only profiles that contain a whole block (n - p_v <= 0)
    for s in itertools.combinations_with_replacement(lev[0], d):   # P symmetric: s sorted wlog
        t = sum(s)
        if t < best and all(any(p[v] > 0 and s[v] >= n - p[v] - 1e-9 for v in range(d)) for p in P): best = t
    return best
if __name__ == "__main__":
    seed = int(sys.argv[1]); T = float(sys.argv[2]); random.seed(seed); t0 = time.time()
    tried = surv = 0; best = (0,); seen = set()
    while time.time() - t0 < T:
        d = random.choice([2, 2, 3, 3, 4]); g = random.choice([10, 12, 15, 20]); q = random.randint(1, 3 if d > 2 else 5)
        gens = []
        for _ in range(q):
            cuts = sorted(random.randint(0, g) for _ in range(d - 1)); c = [0] + cuts + [g]
            gens.append(tuple(sorted((c[i + 1] - c[i] for i in range(d)), reverse=True)))
        key = (g, tuple(sorted(set(gens))))
        if key in seen: continue
        seen.add(key); tried += 1
        P = orbit([tuple(x / g for x in p) for p in set(gens)])
        if len(P) > 40: continue
        n0 = 1.75 * min(max(p) for p in P)
        c0 = cost(P, n0)
        if c0 <= max(.75 + 1e-6, 0): continue
        surv += 1
        x = nstar(P, tl=15)
        if x is None: print("nosol", key); continue
        c = cost(P, min(n0, x[0]))
        if c > best[0]: best = (c, key, x[0], x[2]); print("best c %.4f n %.4f (opt=%s) c0 %.3f" % (c, x[0], x[2] == 0, c0), key, flush=True)
    print("tried", tried, "survivors", surv, "best", best)
