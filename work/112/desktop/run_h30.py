"""Driver: every degree-7/8 instance of H30 with glue.py, in parallel. Writes one line per instance to the log.
Instances: degree 7: Z22 with (a,b) = (5,2), (4,3); degree 8: (3,5) on all of F5_21 and (4,4) on F5_21_convreps.
(Arc reversal swaps N+ and N- and reverses I(v), so these cover every type.)  Usage: python run_h30.py DATA_DIR LOG [workers]"""
import subprocess, sys, os
from concurrent.futures import ThreadPoolExecutor, as_completed
D, LOG = sys.argv[1], sys.argv[2]; W = int(sys.argv[3]) if len(sys.argv) > 3 else 5
here = os.path.dirname(os.path.abspath(__file__))
L = lambda f: [x.strip() for x in open(os.path.join(D, f)) if x.strip()]
jobs = [('F5_22', 1, z, 5, 2, 7) for z in L('F5_22.txt')] + [('F5_22', 1, z, 4, 3, 7) for z in L('F5_22.txt')]
jobs += [('F5_21', i + 1, z, 3, 5, 8) for i, z in enumerate(L('F5_21.txt'))]
jobs += [('F5_21_convreps', i + 1, z, 4, 4, 8) for i, z in enumerate(L('F5_21_convreps.txt'))]
done = set()
if os.path.exists(LOG):
    for l in open(LOG): done.add(tuple(l.split()[:4]))
def run(j):
    f, i, z, a, b, lo = j
    r = subprocess.run([sys.executable, '-I', os.path.join(here, 'glue.py'), z, str(a), str(b), str(lo)], capture_output=True, text=True)
    return f'{f} {i} {a} {b} ' + (r.stdout.strip().splitlines() or ['ERROR ' + r.stderr[-300:].replace(chr(10), ' ')])[-1]
todo = [j for j in jobs if (j[0], str(j[1]), str(j[3]), str(j[4])) not in done]
print(len(jobs), 'instances,', len(todo), 'to do', flush=True)
with ThreadPoolExecutor(W) as ex, open(LOG, 'a') as log:
    for fut in as_completed([ex.submit(run, j) for j in todo]):
        s = fut.result(); log.write(s + '\n'); log.flush()
        if 'UNSAT' not in s: print('ATTENTION', s, flush=True)
print('DONE', flush=True)
