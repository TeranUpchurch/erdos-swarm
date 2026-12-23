import sys
# r=2 search: find disjoint blocks [a,a+k1-1],[b,b+k2-1], k1,k2 in [kmin,kmax], endpoints <= N,
# whose product is a perfect l-th power.  Uses exponent-vector-mod-l signatures and hashing.
N = int(sys.argv[1]); l = int(sys.argv[2]); kmin = int(sys.argv[3]); kmax = int(sys.argv[4])
spf = list(range(N + kmax + 2))
i = 2
while i * i <= N + kmax + 1:
    if spf[i] == i:
        for j in range(i * i, N + kmax + 2, i):
            if spf[j] == j: spf[j] = i
    i += 1
def fac(m):
    d = {}
    while m > 1:
        p = spf[m]; m //= p; d[p] = d.get(p, 0) + 1
    return d
facs = [None, {}] + [fac(m) for m in range(2, N + kmax + 1)]
found = []
for k1 in range(kmin, kmax + 1):
  for k2 in range(k1, kmax + 1):
    table = {}
    def sig(a, k, neg):
        d = {}
        for m in range(a, a + k):
            for p, e in facs[m].items():
                d[p] = (d.get(p, 0) + e) % l
        return tuple(sorted((p, ((-e) % l if neg else e)) for p, e in d.items() if e % l))
    for a in range(2, N + 1):
        s = sig(a, k1, False)
        if not s: found.append(('single', a, k1)); continue
        table.setdefault(s, []).append(a)
    for b in range(2, N + 1):
        s = sig(b, k2, True)
        for a in table.get(s, []):
            if a + k1 <= b or b + k2 <= a:
                if k1 != k2 or a < b:
                    found.append((a, k1, b, k2)); print(l, (a, a + k1 - 1), (b, b + k2 - 1), flush=True)
print('done', len(found))
