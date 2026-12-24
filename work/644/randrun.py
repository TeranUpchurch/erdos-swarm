# driver: python randrun.py r secs nseeds rho1 rho2 ...   (best k* over seeds; at most 2 processes)
import sys, subprocess, re
from concurrent.futures import ThreadPoolExecutor
r, secs, ns = sys.argv[1], sys.argv[2], int(sys.argv[3])
def job(a):
    rho, s = a
    o = subprocess.run([sys.executable, 'randadv.py', r, rho, secs, str(s)], capture_output=True, text=True)
    m = re.search(r'k\* start (\S+) end (\S+)', o.stdout)
    return rho, s, (float(m[1]), float(m[2])) if m else o.stderr[-300:]
jobs = [(rho, s) for rho in sys.argv[4:] for s in range(1, ns + 1)]
with ThreadPoolExecutor(2) as ex: res = list(ex.map(job, jobs))
for rho in sys.argv[4:]:
    good = [x[2] for x in res if x[0] == rho and isinstance(x[2], tuple)]
    bad = [x[2] for x in res if x[0] == rho and not isinstance(x[2], tuple)]
    print('r', r, 'rho', rho, 'best k*', max((g[1] for g in good), default=None), 'all', [(round(a, 4), round(b, 4)) for a, b in good], bad[:1], flush=True)
