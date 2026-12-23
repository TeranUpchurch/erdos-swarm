# check: residue-pattern solutions of the Q-recurrence are exactly solutions of the (a,b,c) system of abc.py
import random
from abc_sys import run
random.seed(5); good = 0
while good < 200:
    m = random.randint(2, 6)
    a = [random.randint(0, 2) for _ in range(m)]; b = [random.randint(0, min(k, 2)) for k in range(m)]; c = [random.randint(1, 3) for _ in range(m)]
    A, B, C, ok = run(a, b, c, 200)
    if not ok: continue
    q = []
    for k in range(200): q += [3*A[k]+2, 3*k+1-3*B[k], 3*C[k]]
    for n in range(3*m, 600):
        i, j = n-q[n-1], n-q[n-2]
        assert 0 <= i < n and 0 <= j < n and q[n] == q[i]+q[j]
    good += 1
print('ok', good)
