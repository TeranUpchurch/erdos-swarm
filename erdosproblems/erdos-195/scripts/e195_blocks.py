"""Adenwalla-style self-similar blocks for Erdos 195 (4-APs).
X_1 = arrangement of [-m,-2] U [1,m-1];  X_{k+1} = concat over a in pi_k of (m*X_k + a).
Listing = 0, X_1, -1, X_2, X_3, ...   (pi_k = piA for odd k, piB for even k).
Staged search: level-2 survivors (X_1, piA), then level-3 with piB, then level-4 check."""
import sys, itertools, random

def first_4ap(seq):
    pos = {v: i for i, v in enumerate(seq)}
    for i, a in enumerate(seq):
        for j in range(i + 1, len(seq)):
            b = seq[j]; r = b - a; c = b + r; ci = pos.get(c)
            if ci is not None and ci > j:
                di = pos.get(c + r)
                if di is not None and di > ci: return (a, b, c, c + r)
    return None

def next_block(X, m, pi):
    return [m * x + a for a in pi for x in X]

def listing(X1, m, pis, levels):
    seq = [0] + X1 + [-1]
    X = X1
    for k in range(1, levels):
        X = next_block(X, m, pis[(k - 1) % len(pis)])
        seq += X
    return seq

def three_ap_free(seq):
    pos = {v: i for i, v in enumerate(seq)}
    for i, a in enumerate(seq):
        for j in range(i + 1, len(seq)):
            c = 2 * seq[j] - a
            if pos.get(c, -1) > j: return False
    return True

if __name__ == '__main__':
    m = int(sys.argv[1]); maxX1 = int(sys.argv[2]); seed = int(sys.argv[3])
    rnd = random.Random(seed)
    base = [x for x in range(-m, m) if x not in (0, -1)]
    # candidate X_1: all perms if small, else random sample; require 0,X1,-1 itself 4AP-free
    if len(base) <= 7:
        X1s = [list(p) for p in itertools.permutations(base)]
    else:
        X1s = []
        while len(X1s) < maxX1:
            p = base[:]; rnd.shuffle(p); X1s.append(p)
    X1s = [X for X in X1s if first_4ap([0] + X + [-1]) is None]
    pis = [list(p) for p in itertools.permutations(range(m))] if m <= 6 else None
    if pis is None:
        pis = []
        seen = set()
        while len(pis) < 3000:
            p = list(range(m)); rnd.shuffle(p)
            if tuple(p) not in seen: seen.add(tuple(p)); pis.append(p)
    print(f"m={m}: {len(X1s)} X1 candidates, {len(pis)} residue orders", flush=True)
    lvl2 = []
    for X1 in X1s:
        for pA in pis:
            if first_4ap(listing(X1, m, [pA], 2)) is None:
                lvl2.append((X1, pA))
    print(f"level-2 survivors: {len(lvl2)}", flush=True)
    lvl3 = []
    for X1, pA in lvl2:
        for pB in pis:
            if first_4ap(listing(X1, m, [pA, pB], 3)) is None:
                lvl3.append((X1, pA, pB))
                if len(lvl3) >= 50: break
        if len(lvl3) >= 50: break
    print(f"level-3 survivors (capped 50): {len(lvl3)}", flush=True)
    for X1, pA, pB in lvl3[:10]:
        s4 = listing(X1, m, [pA, pB], 4)
        print("level-4", "PASS" if first_4ap(s4) is None else "fail", X1, pA, pB, flush=True)
