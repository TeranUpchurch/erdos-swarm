# One adaptive row, then s-1 static rows. usage: python adv1.py tl "p1,p2,p3" "R (6 numbers)" ["R" ...]
# For each request R, tries the vertices of the reply polytope (sum f = 1, 0<=f<=mass-R) plus the centre; prints worst.
import sys, itertools, random
from fractions import Fraction as Fr
from cov import static, triple, E6

def split_graph(mass, edges, F):
    """atoms -> (in F, not in F); pairs survive iff an endpoint is in F"""
    n = len(mass); m2 = [F[a] for a in range(n)] + [mass[a]-F[a] for a in range(n)]
    e2 = []
    for a, b in edges: e2 += [(a, b), (a, b+n), (b, a+n)]
    return m2, e2

def vertices(cap, tot):
    n = len(cap); out = set()
    if sum(cap) <= tot: return [tuple(cap)]
    for perm in itertools.permutations(range(n)):
        r = tot; f = [0]*n
        for a in perm:
            f[a] = min(cap[a], r); r -= f[a]
        out.add(tuple(round(x, 9) for x in f))
    return sorted(out)

def useful(mass, edges):
    live = set()
    for a, b in edges:
        if mass[a] > 1e-9 and mass[b] > 1e-9: live |= {a, b}
    return live

def worst(mass, edges, R, s, tl, target=2/3, stop=True, verbose=False, extra=0, rng=random.Random(1)):
    live = useful(mass, edges)
    cap = [max(0, mass[a]-R[a]) if a in live else 0 for a in range(len(mass))]
    V = vertices(cap, 1.0)
    w = 0; wf = None; pool = []
    cand = V + [tuple(sum(v[i] for v in V)/len(V) for i in range(len(cap)))]
    for _ in range(extra):
        ws = [rng.random()**3 for _ in V]; q = sum(ws); cand.append(tuple(sum(x*v[i] for x, v in zip(ws, V))/q for i in range(len(cap))))
    for f in cand:
        m2, e2 = split_graph(mass, edges, f)
        r = static(m2, e2, s, target=target, tl=tl, pool=pool)
        if len(r) > 2 and r[0] <= target+1e-9: pool = [r[2]]+[x for x in pool if x != r[2]][:30]
        if verbose: print('   f', [round(x, 3) for x in f], round(r[0], 4), flush=True)
        if r[0] > w: w, wf = r[0], f
        if stop and w > target+1e-6 and not verbose: break
    return w, wf, len(V)

if __name__ == '__main__':
    tl = float(sys.argv[1]); p = [float(Fr(x)) for x in sys.argv[2].split(',')]
    for q in sys.argv[3:]:
        R = [float(Fr(x)) for x in q.split(',')]
        print('p', sys.argv[2], 'R', q, 'sum', round(sum(R), 4))
        print('  worst', worst(triple(p), E6, R, 5, tl, stop=False, verbose=True), flush=True)
