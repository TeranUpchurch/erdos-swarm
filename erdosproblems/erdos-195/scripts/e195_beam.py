"""Erdos 195: randomized search for a long 4-AP-free prefix of a listing of Z that covers
[-m, m] for m as large as possible while keeping the values used bounded by B.
A value y is legal iff no earlier pair p<q (in position) has 2q-p = y with 3q-2p unplaced."""
import random, sys

def legal(y, pos, seq):
    for q in seq:
        p = 2 * q - y
        if p != q and p in pos and pos[p] < pos[q] and (3 * q - 2 * p) not in pos:
            return False
    return True

def attempt(B, rnd, steps):
    pos, seq = {}, []
    def cover():
        m = 0
        while m + 1 in pos and -(m + 1) in pos: m += 1
        return m if 0 in pos else -1
    for _ in range(steps):
        unplaced = [v for v in range(-B, B + 1) if v not in pos]
        cand = [v for v in unplaced if legal(v, pos, seq)]
        if not cand: break
        # prefer small |v|, with noise
        cand.sort(key=lambda v: abs(v) + rnd.random() * 3)
        y = cand[0] if rnd.random() < 0.7 else rnd.choice(cand[:5])
        pos[y] = len(seq); seq.append(y)
    return cover(), seq

if __name__ == '__main__':
    B, trials, steps = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    rnd = random.Random(1)
    best = (-1, None)
    for t in range(trials):
        c, s = attempt(B, rnd, steps)
        if c > best[0]: best = (c, s)
    print(f"B={B}: best full coverage [-m,m] with m={best[0]}, prefix length {len(best[1])}")
    print(best[1][:60])
