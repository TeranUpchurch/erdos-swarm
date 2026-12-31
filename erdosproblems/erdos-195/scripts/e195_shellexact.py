"""Exact shell-by-shell search. Listing = base order of (-L1, L1), then shells S_i = {L_i <= |x| < q L_i}.
Append y legal iff for every earlier pair p<q (positions) with 2q-p = y, the value 3q-2p is already placed.
x unplaced in current shell is DEAD if some placed pair p<q has 2q-p = x and |3q-2p| >= Q (never available)."""
import sys, time
sys.setrecursionlimit(100000)
from e195_shells import base_order, check_4ap
def legal(y, pos, seq):
    for q in seq:
        p = 2*q - y
        if p in pos and pos[p] < pos[q] and (3*q - 2*p) not in pos: return False
    return True
def dead(x, pos, seq, Q):
    for q in seq:
        p = 2*q - x
        if p in pos and pos[p] < pos[q]:
            w = 3*q - 2*p
            if w not in pos and abs(w) >= Q: return True
    return False
def fill_shell(seq, pos, S, Q, tlim):
    t0 = time.time(); nodes=[0]; Sset=set(S)
    def rec(rem):
        nodes[0]+=1
        if not rem: return True
        if time.time()-t0 > tlim: return None
        if any(dead(x, pos, seq, Q) for x in rem): return False
        cand = [x for x in rem if legal(x, pos, seq)]
        cand.sort(key=lambda x: -abs(x))
        for x in cand:
            pos[x]=len(seq); seq.append(x); rem.discard(x)
            r = rec(rem)
            if r: return True
            seq.pop(); del pos[x]; rem.add(x)
            if r is None: return None
        return False
    r = rec(set(S))
    return r, nodes[0]
L1, q, nsh, tl = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
seq = base_order(L1); pos = {v:i for i,v in enumerate(seq)}
assert check_4ap(seq) is None
L = L1
for i in range(nsh):
    Q = q*L
    S = [x for x in range(-Q+1, Q) if abs(x) >= L]
    r, n = fill_shell(seq, pos, S, Q, tl)
    print(f"shell {i} [{L},{Q}) size {len(S)}: {'OK' if r else r}  nodes {n}", flush=True)
    if not r: break
    L = Q
print("length", len(seq), "4AP check:", check_4ap(seq))
