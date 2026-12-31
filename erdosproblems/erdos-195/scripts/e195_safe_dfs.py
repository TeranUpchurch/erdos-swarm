"""Safety-preserving backtracking search for a listing of Z (or N0) with no monotone 4-AP.
Invariant: the word P is 'safe' = P followed by the rest of the universe in <| order is 4AP-free.
Appending x keeps safety iff
  (i)  no earlier a with c=2x-a, d=3x-2a both unused (in universe) and c <| d, and
  (ii) no earlier pair a<b (positions) with 2b-a = x and d=3b-2a unused (in universe).
"""
import sys
from e195_ho import lt

class Search:
    def __init__(self, Z, vbound, budget):
        self.Z, self.vb, self.budget = Z, vbound, budget
        self.P, self.pos = [], {}
    def inU(self, v): return self.Z or v >= 0
    def violations(self, x):
        out = []
        P, pos = self.P, self.pos
        for a in P:
            c, d = 2 * x - a, 3 * x - 2 * a
            if self.inU(c) and self.inU(d) and c not in pos and d not in pos and lt(c, d):
                out.append(('pair', c, d))
        for b in P:
            a = 2 * b - x
            if a in pos and pos[a] < pos[b]:
                d = 3 * b - 2 * a
                if self.inU(d) and d not in pos:
                    out.append(('triple', d))
        return out
    def push(self, x): self.pos[x] = len(self.P); self.P.append(x)
    def pop(self): x = self.P.pop(); del self.pos[x]
    def place(self, x, depth, stack):
        """try to get x into P (appending prerequisites first); on failure restore state."""
        if x in self.pos: return True
        if abs(x) > self.vb or depth > 40 or x in stack or self.budget <= 0: return False
        self.budget -= 1
        mark = len(self.P)
        stack.add(x)
        while True:
            v = self.violations(x)
            if not v:
                self.push(x); stack.discard(x); return True
            # choose the violation with fewest options; try remedies smallest |value| first
            v.sort(key=lambda t: len(t))
            opts = sorted(set(v[0][1:]), key=abs)
            done = False
            for y in opts:
                save = len(self.P)
                if self.place(y, depth + 1, stack):
                    done = True; break
                while len(self.P) > save: self.pop()
            if not done:
                while len(self.P) > mark: self.pop()
                stack.discard(x); return False

def run(Z, N, vb, budget):
    s = Search(Z, vb, budget)
    order = [0] + [v for k in range(1, N + 1) for v in ((-k, k) if Z else (k,))]
    for t in order:
        if not s.place(t, 0, set()):
            return s, t
    return s, None

if __name__ == '__main__':
    Z = sys.argv[1] == 'Z'
    N, vb, budget = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    s, fail = run(Z, N, vb, budget)
    print(f"{'Z' if Z else 'N0'}: placed {len(s.P)}; first failure target: {fail}; max|v| {max(map(abs, s.P))}")
    print(" prefix:", s.P[:30])
