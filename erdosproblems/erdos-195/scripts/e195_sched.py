"""Erdos 195 exploration.  Build a listing of Z (bijection N -> Z) avoiding monotone 4-APs.
Invariant: placing y is legal iff for every earlier pair p (before) q with 2q-p = y,
the value 3q-2p is already placed.  (Then no 3-AP in position order ever has an unplaced
continuation, so no monotone 4-AP is ever completed.)
Strategy: repeatedly take the unplaced value of least |v| as target and place its
prerequisites first (recursive, depth-first), reporting how prerequisite demand grows."""
import sys

def run(N, order_key, limit_vals):
    pos = {}          # value -> position
    seq = []
    def demands(y):
        # pairs (p,q), pos[p] < pos[q], 2q - p = y  -> need 3q-2p placed
        need = []
        for q in seq:
            p = 2 * q - y
            if p != q and p in pos and pos[p] < pos[q]:
                w = 3 * q - 2 * p
                if w not in pos:
                    need.append(w)
        return need
    def place(y, stack):
        if y in pos: return True
        if y in stack or len(stack) > 200 or abs(y) > limit_vals: return False
        stack.add(y)
        while True:
            need = demands(y)
            if not need: break
            need.sort(key=order_key)
            if not place(need[0], stack):
                stack.discard(y); return False
        stack.discard(y)
        pos[y] = len(seq); seq.append(y)
        return True
    maxval = 0
    for t in sorted(range(-N, N + 1), key=order_key):
        if t in pos: continue
        if not place(t, set()):
            return seq, t
        maxval = max(maxval, max(abs(v) for v in seq[-50:]))
    return seq, None

if __name__ == '__main__':
    N = int(sys.argv[1])
    keys = {
        'abs_pos_first': lambda v: (abs(v), -v),
        'abs_neg_first': lambda v: (abs(v), v),
    }
    for name, k in keys.items():
        seq, fail = run(N, k, 50 * N)
        mx = max(abs(v) for v in seq)
        print(f"{name}: placed {len(seq)} values, max|v| used {mx}, fail at {fail}")
        print("  first 40:", seq[:40])
