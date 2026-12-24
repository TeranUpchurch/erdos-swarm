# Hill-climb over box families (d blocks) maximising tau subject to (r,2) (MILP from boxfam).
# usage: python boxlocal.py r d seconds seed [grid]
import sys, time, random
sys.argv = sys.argv[:5] + sys.argv[5:]
r, d, LIM, seed = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4])
G = int(sys.argv[5]) if len(sys.argv) > 5 else 24
import boxfam_core as bc
rnd = random.Random(seed); t0 = time.time()
bc.setup(r, d)
def valid(n, a, b): return all(x > 0 for x in n) and all(0 <= a[j] <= b[j] <= n[j] for j in range(d)) and sum(a) <= 1 <= sum(b)
# start: complete family at the conjectured value split into d blocks
import fractions
c0 = {7: 0.75, 8: 5 / 7, 9: 2 / 3, 10: 0.6, 12: 0.5}[r]
best = None
while time.time() - t0 < LIM:
    if best is None or rnd.random() < 0.1:
        n = [rnd.randint(1, 2 * G) / G for _ in range(d)]
        a = [rnd.randint(0, int(x * G)) / G * rnd.choice([0, 0.5, 1]) for x in n]
        b = [rnd.uniform(a[j], n[j]) for j, x in enumerate(n)]; b = [round(x * G) / G for x in b]
        if not valid(n, a, b): continue
        cur = (bc.tau(n, a, b), n, a, b)
        if bc.bad(n, a, b, 20) is not False: cur = (0, n, a, b)
    else:
        t, n, a, b = cur; n, a, b = n[:], a[:], b[:]
        for _ in range(rnd.choice([1, 1, 2, 3])):
            v = rnd.choice([n, a, b]); j = rnd.randrange(d); v[j] = max(0, v[j] + rnd.choice([-1, 1]) / G)
        if not valid(n, a, b): continue
        t2 = bc.tau(n, a, b)
        if t2 < t - 1e-9: continue
        if bc.bad(n, a, b, 20) is not False: continue
        cur = (t2, n, a, b)
    if best is None or cur[0] > best[0] + 1e-9:
        best = cur; print('r', r, 'tau %.4f' % cur[0], 'n', [round(x * G) for x in cur[1]], 'a', [round(x * G) for x in cur[2]], 'b', [round(x * G) for x in cur[3]], '/%d' % G, '%.0fs' % (time.time() - t0), flush=True)
print('best', best[0], 'target', c0)
