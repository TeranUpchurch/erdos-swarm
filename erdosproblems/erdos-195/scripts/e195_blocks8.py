"""Incremental DFS over residue orders for self-similar block listings (Erdos 195, 4-APs)."""
import sys, random, time

class Lst:
    def __init__(self): self.seq, self.pos = [], {}
    def ok_append(self, y):
        pos = self.pos
        for c in self.seq:
            r = y - c
            b = c - r; a = b - r
            pb = pos.get(b)
            if pb is not None and pb < pos[c]:
                pa = pos.get(a)
                if pa is not None and pa < pb: return False
        return True
    def push(self, y): self.pos[y] = len(self.seq); self.seq.append(y)
    def pop(self): y = self.seq.pop(); del self.pos[y]
    def push_block(self, B):
        n = 0
        for y in B:
            if not self.ok_append(y):
                for _ in range(n): self.pop()
                return False
            self.push(y); n += 1
        return True
    def pop_n(self, n):
        for _ in range(n): self.pop()

def dfs_pi(L, X, m, used, pi, tlim, t0, sols, maxsols):
    if len(pi) == m:
        sols.append(list(pi)); return len(sols) >= maxsols
    if time.time() - t0 > tlim: return True
    for a in range(m):
        if a in used: continue
        B = [m * x + a for x in X]
        if L.push_block(B):
            used.add(a); pi.append(a)
            stop = dfs_pi(L, X, m, used, pi, tlim, t0, sols, maxsols)
            pi.pop(); used.discard(a); L.pop_n(len(B))
            if stop: return True
    return False

def rand_3apfree(vals, rnd):
    from functools import cmp_to_key
    s = rnd.getrandbits(32) - (1 << 31)
    def lt(a, b):
        x = a ^ b; low = x & -x; return bool((a ^ s) & low)
    out = sorted(vals, key=cmp_to_key(lambda a, b: -1 if lt(a, b) else 1))
    return out[::-1] if rnd.random() < 0.5 else out
def _old_rand(vals, rnd):
    for _ in range(1000):
        rem = vals[:]; rnd.shuffle(rem); seq, pos = [], {}
        ok = True
        while rem:
            for i, x in enumerate(rem):
                if not any((2 * v - x) in pos and pos[2 * v - x] < pos[v] for v in seq):
                    pos[x] = len(seq); seq.append(x); rem.pop(i); break
            else:
                ok = False; break
        if ok: return seq
    return None

if __name__ == '__main__':
    m, nX1, tl, seed = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4])
    rnd = random.Random(seed)
    base = [x for x in range(-m, m) if x not in (0, -1)]
    best = 0
    for t in range(nX1):
        X1 = rand_3apfree(base, rnd)
        L = Lst()
        if not L.push_block([0] + X1 + [-1]): continue
        sols = []
        dfs_pi(L, X1, m, set(), [], tl, time.time(), sols, 20)
        if not sols: continue
        # level 3: for each level-2 order piA, search piB on X2
        for pA in sols:
            X2 = [m * x + a for a in pA for x in X1]
            L.push_block(X2)
            sols3 = []
            dfs_pi(L, X2, m, set(), [], tl, time.time(), sols3, 5)
            if sols3:
                print(f"LEVEL-3 SUCCESS X1={X1} piA={pA} piB={sols3[0]}", flush=True)
                # level 4 with alternating piA
                X3 = [m * x + a for a in sols3[0] for x in X2]
                L.push_block(X3)
                s4 = []
                dfs_pi(L, X3, m, set(), [], tl * 3, time.time(), s4, 1)
                print("   level-4:", s4[:1], flush=True)
                L.pop_n(len(X3))
            L.pop_n(len(X2))
            best = max(best, 2 + (1 if sols3 else 0))
        print(f"X1 #{t}: level-2 orders {len(sols)}", flush=True)
    print("best level reached:", best)
