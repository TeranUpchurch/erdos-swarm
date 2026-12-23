# residue patterns y: Z/T->Z/T with y_r = y_{r-y_{r-1}} + y_{r-y_{r-2}} (mod T); print those with largest image, up to shift
import sys
def patterns(T, minimg):
    out = set(); y = [None]*T
    def ok(final=False):
        for r in range(T):
            p, q = y[(r-1) % T], y[(r-2) % T]
            if None in (p, q, y[r]): continue
            u, v = y[(r-p) % T], y[(r-q) % T]
            if None in (u, v): continue
            if (u+v-y[r]) % T: return False
        return True
    def rec(i, used):
        if len(used)+T-i < minimg: return
        if i == T:
            out.add(min(tuple(y[j:]+y[:j]) for j in range(T))); return
        for v in range(T):
            y[i] = v
            if ok(): rec(i+1, used | {v})
        y[i] = None
    rec(0, frozenset()); return sorted(out)
for T in map(int, sys.argv[1].split(',')):
    for mi in range(T, 0, -1):
        P = patterns(T, mi)
        if P: print(T, 'max image', mi, 'count', len(P), P[:12], flush=True); break
