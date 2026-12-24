# One adaptive request, then r-4 static ones, from a triple state p (c = 0), named size t.
# value = min over named x of max over VERTEX extras e of stat(reply, r-4).  (Interior e are not checked: exploration only.)
# usage: python adapt1.py r t D a,b,c secs grid seed
import sys, time, random
import numpy as np
from g9 import stat, init, reply, vertices

def worst(at, x, t, bit, s, T, bound, memo_first):
    n = sum(a[1] for a in at); E = max(0.0, n-1-sum(x)); rem = [a[1]-z for a, z in zip(at, x)]
    vs = vertices(rem, E); w = 0.0; arg = None
    vs.sort(key=lambda e: min([sum(abs(p-q) for p, q in zip(e, f)) for f in memo_first] or [0]))
    for e in vs:
        st = reply(at, [p+q for p, q in zip(x, e)], bit)
        v = stat(st, s, T, target=t)
        if v >= bound-1e-9: v = min(v, stat(st, s, 3*T, target=t))      # second chance before rejecting x
        if v > w: w = v; arg = e
        if w >= bound-1e-9: break
    return w, arg

def run(r, t, p, T, grid, seed):
    random.seed(seed); np.random.seed(seed); at = init(p); t0 = time.time(); s = r-4; U = int(round(t*grid))
    mass = [int(round(a[1]*grid)) for a in at]; k = len(at); best = (9.0, None, None); memo = []; tried = set()
    def rand():
        x = [0]*k; order = list(range(k)); random.shuffle(order); left = U
        for i in order:
            c = random.choice([mass[i], mass[i], (mass[i]+1)//2, 0]); c = min(c, left); x[i] = c; left -= c
        for i in order:
            c = min(left, mass[i]-x[i]); x[i] += c; left -= c
        return tuple(x)
    cur = None; cnt = 0
    while time.time()-t0 < T:
        if cur is None or random.random() < .35: x = rand()
        else:
            x = list(cur); i, j = random.randrange(k), random.randrange(k); d = random.choice([1, 1, 2])
            if i == j or x[i] < d or x[j]+d > mass[j]: continue
            x[i] -= d; x[j] += d; x = tuple(x)
        if x in tried: continue
        tried.add(x); cnt += 1
        w, e = worst(at, [z/grid for z in x], t, 3, s, .12, best[0], memo)
        if e is not None: memo = [e]+memo[:3]
        if w < best[0]-1e-9:
            best = (w, x, e); cur = x
            if w <= t+1e-9: break
    return best, cnt, at

def job(a): return a, run(*a)

if __name__ == '__main__':
    from concurrent.futures import ProcessPoolExecutor
    r = int(sys.argv[1]); t = float(eval(sys.argv[2])); D = int(sys.argv[3]); T = float(sys.argv[5]); g = int(sys.argv[6])
    jobs = [(r, t, tuple(int(z)/D for z in q.split(',')), T, g, int(sys.argv[7])) for q in sys.argv[4].split('/')]
    with ProcessPoolExecutor(2) as ex:
        for a, (b, c, at) in ex.map(job, jobs):
            print('r', r, 't %.4f' % t, 'p*%d' % D, [round(z*D, 2) for z in a[2]], 'worst after 1 adaptive: %.4f' % b[0], 'atoms', [x[0] for x in at], 'x/%d' % g, b[1], 'bad e', None if b[2] is None else [round(z*g, 2) for z in b[2]], 'tried', c, flush=True)
