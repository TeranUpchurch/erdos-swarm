"""cert_g19: LRAT-certify gluing calls of run_g19.py. Builds the same base formula as run_g19.py,
adds the graph H as unit clauses, solves with the cadical binary writing an LRAT proof and checks it
with lrat-check. One result line per graph.
Usage: python cert_g19.py HFILE IDX1,IDX2,... LOG CADICAL LRATCHECK
"""
import os, subprocess, sys, time, itertools
here = os.path.dirname(os.path.abspath(__file__))
hfile, idxs, logf, CAD, CHK = sys.argv[1], [int(x) for x in sys.argv[2].split(',')], sys.argv[3], sys.argv[4], sys.argv[5]
src = open(os.path.join(here, 'run_g19.py'), encoding='utf8').read().split('\ndone = set()')[0]
sys.argv = ['run_g19.py', hfile, '0', '0', os.devnull]
g = {'__name__': 'cert'}; exec(compile(src, 'run_g19.py', 'exec'), g)
cl, A, I, pool = g['cl'], g['A'], g['I'], g['pool']
lines = [l.split() for l in open(hfile)]
done = set()
if os.path.exists(logf):
    for l in open(logf):
        p = l.split()
        if len(p) > 2 and p[0] == 'G': done.add(int(p[1]))
base = ''.join(' '.join(map(str, c)) + ' 0\n' for c in cl)
tag = f'{os.getpid()}'
for idx in idxs:
    if idx in done: continue
    h = lines[idx][0]; out = [int(h[8 * i:8 * i + 8], 16) for i in range(19)]
    units = [A(I[i], I[j]) if (out[i] >> j & 1) else -A(I[i], I[j]) for i, j in itertools.permutations(range(19), 2)]
    cnf, prf = f'g{tag}.cnf', f'g{tag}.lrat'
    with open(cnf, 'w') as f:
        f.write(f'p cnf {pool.top} {len(cl) + len(units)}\n'); f.write(base)
        f.write(''.join(f'{u} 0\n' for u in units))
    t0 = time.time()
    s = subprocess.run([CAD, '-q', '--lrat=true', '--binary=false', cnf, prf], capture_output=True, text=True)
    ok = s.returncode == 20
    if ok:
        c = subprocess.run([CHK, cnf, prf], capture_output=True, text=True)
        o = (c.stdout + c.stderr).upper(); ok = c.returncode == 0 and 'VERIFIED' in o and 'NOT VERIFIED' not in o and 'FAIL' not in o; msg = (c.stdout + c.stderr)[-200:]
    else: msg = f'solver rc {s.returncode}'
    with open(logf, 'a') as lg:
        lg.write(f"G {idx} {'UNSAT-CERTIFIED' if ok else 'CHECKFAIL'} {time.time() - t0:.1f}s {os.path.getsize(prf) if os.path.exists(prf) else 0} {'' if ok else msg.replace(chr(10), ' ')}\n")
    for f in (cnf, prf):
        if os.path.exists(f): os.remove(f)
print('DONE', flush=True)
