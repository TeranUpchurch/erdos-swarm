"""Certify one shard of the H30 instances: generate DIMACS with glue.py, solve with the cadical binary
writing an LRAT proof, and check the proof with lrat-check. One result line per instance.
Usage: python lrat_shard.py DATA_DIR SHARD NSHARDS LIMIT CADICAL LRATCHECK"""
import os, subprocess, sys, time
D, k, K, lim, CAD, CHK = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5], sys.argv[6]
here = os.path.dirname(os.path.abspath(__file__))
L = lambda f: [x.strip() for x in open(os.path.join(D, f)) if x.strip()]
jobs = [('F5_22', 1, z, 5, 2, 7) for z in L('F5_22.txt')] + [('F5_22', 1, z, 4, 3, 7) for z in L('F5_22.txt')]
jobs += [('F5_21', i + 1, z, 3, 5, 8) for i, z in enumerate(L('F5_21.txt'))]
jobs += [('F5_21_convreps', i + 1, z, 4, 4, 8) for i, z in enumerate(L('F5_21_convreps.txt'))]
mine = [j for n, j in enumerate(jobs) if n % K == k]
if lim > 0: mine = mine[:lim]
bad = 0
for f, i, z, a, b, lo in mine:
    t0 = time.time(); tag = f'{f} {i} {a} {b}'
    g = subprocess.run([sys.executable, os.path.join(here, 'glue.py'), z, str(a), str(b), str(lo), 'x.cnf'], capture_output=True, text=True)
    if 'wrote' not in g.stdout:
        print(tag, 'NOCNF', g.stdout.strip()[-200:], g.stderr.strip()[-200:], flush=True)
        if 'UNSAT (degree window' not in g.stdout: bad += 1
        continue
    s = subprocess.run([CAD, '-q', '--lrat', '--no-binary', 'x.cnf', 'x.lrat'], capture_output=True, text=True)
    if s.returncode != 20:
        print(tag, 'SOLVER', s.returncode, s.stdout[-300:], flush=True); bad += 1; continue
    c = subprocess.run([CHK, 'x.cnf', 'x.lrat'], capture_output=True, text=True)
    out = (c.stdout + c.stderr)
    ok = c.returncode == 0 and 'VERIFIED' in out.upper() and 'NOT VERIFIED' not in out.upper() and 'FAIL' not in out.upper()
    print(tag, 'UNSAT-CERTIFIED' if ok else 'CHECKFAIL', f'{time.time()-t0:.1f}s', os.path.getsize('x.lrat'), '' if ok else out[-300:].replace('\n', ' '), flush=True)
    bad += not ok
print('SHARD', k, 'of', K, 'instances', len(mine), 'bad', bad)
sys.exit(1 if bad else 0)
