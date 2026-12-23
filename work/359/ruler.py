"""Strictly increasing gap sequences a_1<..<a_K starting at 1; mex = least positive integer not a block sum.
Maximise mex after K gaps (any extension keeping coverage needs next gap <= mex). Exhaustive then beam."""
import sys
def blocks(a_bits_suffix, g):  # suffix-sum set as int bitmask (bit s set if s is a sum of a block ending at last), includes 0
    return a_bits_suffix << g
def mex(c):
    t = ~c; return (t & -t).bit_length() - 1
mode = sys.argv[1]; Kmax = int(sys.argv[2]); W = int(sys.argv[3]) if len(sys.argv) > 3 else 0
if mode == 'full':
    best = {}
    def rec(a, suf, cov, mx, K):
        if mx > best.get(K, (0,))[0]: best[K] = (mx, tuple(a))
        if K == Kmax: return
        for g in range(a[-1] + 1, mx + 1):
            s = suf << g; c = cov | s
            rec(a + [g], s | 1, c, mex(c), K + 1)
    # cov has bit 0 set; suf includes empty block bit 0
    rec([1], 0b11, 0b11, 2, 1)
    for K in sorted(best): print(K, best[K][0], round(best[K][0] / K**2, 3), best[K][1])
else:
    states = [((1,), 0b11, 0b11, 2)]
    for K in range(2, Kmax + 1):
        new = []
        for a, suf, cov, mx in states:
            hi = mx
            for g in range(a[-1] + 1, hi + 1):
                s = suf << g; c = cov | s; m2 = mex(c)
                lim = 1 << (6 * K * 6)
                new.append((m2, (c & (lim - 1)).bit_count(), a + (g,), s | 1, c))
        new.sort(key=lambda t: (-t[0] - 0.5 * t[1] / 1, t[2][-1]))
        # keep half by mex, half by coverage count within next horizon
        A = sorted(new, key=lambda t: -t[0])[:W // 2]
        B = sorted(new, key=lambda t: -((t[4] & ((1 << (K * K // 2 + 4)) - 1)).bit_count()))[:W // 2]
        seen = {};
        for t in A + B: seen[t[2]] = (t[2], t[3], t[4], t[0])
        states = list(seen.values())
        if K % 5 == 0 or K <= 12:
            b = max(states, key=lambda t: t[3]); print(K, b[3], round(b[3] / K**2, 3), b[0][:40], flush=True)
