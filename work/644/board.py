# Exact board-game solver. Board n x n (rows E1, cols E2). Player names P x Q, |P|+|Q|=T; reply is a rectangle
# containing it with |P'|+|Q'|=K.  Can the player clear the board in m moves?
# usage: python board.py n T K minMoves maxMoves secondsLimit
import sys, time, itertools
import numpy as np
n, T, K, M0, M1, LIM = map(int, sys.argv[1:7])
R = range(n); sub = [[sum(1 << i for i in c) for c in itertools.combinations(R, a)] for a in range(n + 1)]
def rect(P, Q): return sum(Q << (r * n) for r in R if P >> r & 1)
rid = {}; rm = []
for a in range(n + 1):
    b = K - a
    if 0 <= b <= n:
        for P in sub[a]:
            for Q in sub[b]: rid[P, Q] = len(rm); rm.append(rect(P, Q))
rm = np.array(rm, dtype=np.uint64)
moves = []; idx = []
for a in range(1, T):
    b = T - a
    if a > n or b > n: continue
    for P in sub[a]:
        for Q in sub[b]:
            l = [j for (P2, Q2), j in rid.items() if P2 & P == P and Q2 & Q == Q]
            moves.append((P, Q)); idx.append(l)
L = max(map(len, idx)); idx = np.array([l + [l[0]] * (L - len(l)) for l in idx])
pc = [bin(i).count('1') for i in range(1 << n)]; FM = (1 << n) - 1
def canon(u):
    rows = [(u >> (r * n)) & FM for r in R]
    for _ in range(2):
        rows.sort(key=lambda x: (pc[x], x))
        cols = []
        for c in R:
            v = s = 0
            for r in R:
                if rows[r] >> c & 1: v |= 1 << r; s += 1 + 16 * pc[rows[r]]
            cols.append((s, v))
        cols.sort(); rows = [sum(((cols[c][1] >> r) & 1) << c for c in R) for r in R]
    rows.sort(key=lambda x: (pc[x], x))
    return rows
class TO(Exception): pass
memo = {}; t0 = time.time(); nodes = 0
def win(u, m):
    global nodes
    if u == 0: return True
    if m == 0: return False
    rows = canon(u); o = 0
    for x in rows: o |= x
    if sum(1 for x in rows if x) + pc[o] <= T: return True
    if m == 1: return False
    u = sum(x << (r * n) for r, x in enumerate(rows))
    k = (u, m); c = memo.get(k)
    if c is not None: return c
    nodes += 1
    if nodes % 64 == 0 and time.time() - t0 > LIM: raise TO
    tot = bin(u).count('1'); cl = np.bitwise_count(rm & np.uint64(u)).astype(np.int16)
    mn = cl[idx].min(axis=1); mx = int(mn.max()); res = False
    if mx * m >= tot:
        order = np.argsort(-mn, kind='stable'); seen = set()
        for j in order:
            if mn[j] + (m - 1) * mx < tot: break
            P, Q = moves[j]; key = (tuple(rows[r] for r in R if P >> r & 1), Q)
            if key in seen: continue
            seen.add(key); l = np.unique(idx[j]); l = l[np.argsort(cl[l], kind='stable')]; ok = True; done = set()
            for i in l:
                v = u & ~int(rm[i])
                if v in done: continue
                done.add(v)
                if not win(v, m - 1): ok = False; break
            if ok: res = True; break
    memo[k] = res; return res
sys.setrecursionlimit(10000)
try:
    for m in range(M0, M1 + 1):
        w = win((1 << (n * n)) - 1, m); print('n', n, 'T', T, 'K', K, 'moves', m, 'WIN' if w else 'lose', 'nodes', nodes, '%.1fs' % (time.time() - t0), flush=True)
        if w: break
except TO: print('timeout at m', m, 'nodes', nodes)
