"""Shell construction for Erdos 195.
Listing = base shell (|x| < L1) then shells S_i = {x : L_i <= |x| < q L_i}, L_{i+1} = q L_i.
Each shell ordered 3AP-free with 'near-doubling' precedence constraints:
  C1: c,d in S, |2c-d| < L, |3c-2d| < L        => d before c
  C2: b,c in S, |2b-c| < L, |2c-b| >= Q         => c before b
Then verify the whole concatenated listing is monotone-4AP-free by brute force."""
import sys, random

def constraints(L, Q):
    S = [x for x in range(-Q + 1, Q) if abs(x) >= L]
    Sset = set(S)
    pred = {x: set() for x in S}       # pred[x] = elements that must come before x
    for c in S:
        for d in S:
            if c == d: continue
            if abs(2*c - d) < L and abs(3*c - 2*d) < L: pred[c].add(d)
            if abs(2*c - d) < L and abs(2*d - c) >= Q: pred[c].add(d)   # (b=c, c=d) naming: d before c
    return S, pred

def order_shell(S, pred, rnd, tries=200):
    for _ in range(tries):
        placed, pos = [], {}
        remaining = set(S)
        ok = True
        while remaining:
            avail = [x for x in remaining if pred[x] <= pos.keys()]
            rnd.shuffle(avail)
            for x in avail:
                # appending x must not complete a 3AP u < v < x (positions)
                bad = False
                for v in placed:
                    u = 2*v - x
                    if u in pos and pos[u] < pos[v]: bad = True; break
                if not bad:
                    pos[x] = len(placed); placed.append(x); remaining.discard(x); break
            else:
                ok = False; break
        if ok: return placed
    return None

def base_order(L):
    # 3AP-free order of (-L, L) via 2-adic reverse-colex (Ho's order is 3AP-free on Z)
    from functools import cmp_to_key
    def lt(m, n):
        x = m ^ n; low = x & -x; return bool(m & low)
    vals = list(range(-L + 1, L))
    return sorted(vals, key=cmp_to_key(lambda a, b: -1 if lt(a, b) else (1 if lt(b, a) else 0)))

def check_4ap(seq):
    pos = {v: i for i, v in enumerate(seq)}
    n = len(seq)
    for i in range(n):
        a = seq[i]
        for j in range(i + 1, n):
            b = seq[j]; r = b - a
            c = b + r; ci = pos.get(c)
            if ci is not None and ci > j:
                d = c + r; di = pos.get(d)
                if di is not None and di > ci:
                    return (a, b, c, d)
    return None

if __name__ == '__main__':
    L1, q, nshells, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    rnd = random.Random(seed)
    seq = base_order(L1)
    L = L1
    for i in range(nshells):
        Q = q * L
        S, pred = constraints(L, Q)
        ncons = sum(len(p) for p in pred.values())
        o = order_shell(S, pred, rnd)
        if o is None:
            print(f"shell {i} [{L},{Q}): no order found ({len(S)} elems, {ncons} constraints)"); break
        seq += o
        print(f"shell {i} [{L},{Q}): ordered {len(S)} elems, {ncons} constraints")
        L = Q
    bad = check_4ap(seq)
    print("listing length", len(seq), "| monotone 4AP found:", bad)
