# negative controls for verify8.py: tampered certificates must be rejected
import pickle, subprocess, sys
D = pickle.load(open('cert8_rep0.pkl', 'rb'))
E = dict(D); E['leaves'] = D['leaves'][1:]; pickle.dump(E, open('neg_a.pkl', 'wb'))          # a leaf removed
E = dict(D); L = list(D['leaves']); p, pat = L[0]; pat = list(pat); pat[1] = (pat[1][0],) if len(pat[1]) > 1 else ((1 << 5)-1,)
pat[0] = (1,)                                                                              # W only in row 0
L[0] = (p, tuple(pat)); E['leaves'] = L; pickle.dump(E, open('neg_b.pkl', 'wb'))
P = pickle.load(open('cert8_prof_B.pkl', 'rb')); F = dict(P); F['leaves'] = [(p, 'K2q' if x == 'K1p' else x) for p, x in P['leaves']]
pickle.dump(F, open('neg_c.pkl', 'wb'))                                                    # wrong linear test
for f in ['neg_a.pkl', 'neg_b.pkl', 'neg_c.pkl']:
    r = subprocess.run([sys.executable, 'verify8.py', f], capture_output=True, text=True)
    print(f, 'REJECTED' if r.returncode != 0 else 'ACCEPTED (BAD)', (r.stderr.strip().splitlines() or [''])[-1][:120])
