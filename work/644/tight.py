# First-order analysis at a tight static state (extras 0): r=9, k=1, t=2/3, n=5/3.
# For state p and perturbation dp, prints exact LP value for the best H found, with rows' prices.
# usage: python tight.py denom a,b,c/a,b,c/... secs restarts_seed
import sys, random, time
import numpy as np
from g9 import stat, init
def job(a):
    D, p, T, sd = a; random.seed(sd); np.random.seed(sd)
    return p, stat(init([x/D for x in p]), 6, T, stall=60, want=True)
if __name__ == '__main__':
    from concurrent.futures import ProcessPoolExecutor
    D = int(sys.argv[1]); T = float(sys.argv[3])
    jobs = [(D, tuple(map(float, q.split(','))), T, sd) for q in sys.argv[2].split('/') for sd in range(int(sys.argv[4]))]
    best = {}
    with ProcessPoolExecutor(2) as ex:
        for p, v in ex.map(job, jobs):
            if p not in best or v[0] < best[p][0]: best[p] = v
    for p, (L, at, use) in best.items():
        print('p*%d' % D, p, 'n %.4f' % (3-sum(p)/D), 'static L %.5f' % L, 'L/t %.4f' % (L*1.5))
        print('    ', [(at[v][0], [i+3 for i in range(6) if S >> i & 1], round(float(x)*D, 2)) for v, S, x in sorted(use)], flush=True)
