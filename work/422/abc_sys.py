# Q(3k)=3a_k+2, Q(3k+1)=3k+1-3b_k, Q(3k+2)=3c_k  reduces Q(n)=Q(n-Q(n-1))+Q(n-Q(n-2)) to
#  a_k = a_{k-c_{k-1}} + c_{b_{k-1}}
#  b_k = b_{k-c_{k-1}} + c_{k-1} - c_{k-1-a_k}
#  c_k = 1 + b_k - b_{b_k} + a_{k-a_k}
import sys, random, time
def run(a, b, c, N):
    a, b, c = a[:], b[:], c[:]
    for k in range(len(a), N):
        u = c[k-1]
        if u < 1 or u > k or not 0 <= b[k-1] < k: return a, b, c, False
        x = a[k-u]+c[b[k-1]]
        if x < 0 or k-1-x < 0: return a, b, c, False
        y = b[k-u]+u-c[k-1-x]
        a.append(x); b.append(y)
        if not 0 <= y <= k or k-x < 0: b.pop(); a.pop(); return a, b, c, False
        z = 1+y-b[y]+a[k-x]
        c.append(z)
    return a, b, c, True
def rough(s): return max(abs(s[i+1]-s[i]) for i in range(len(s)//2, len(s)-1))
def miss(s):
    h = min(s[len(s)//2:]); st = set(s); return sum(1 for v in range(max(s[:8]), h) if v not in st), h
if __name__ == '__main__':
    random.seed(int(sys.argv[1])); T = time.time(); best = {}; tot = alive = 0
    while time.time()-T < float(sys.argv[2]):
        m = random.randint(1, 7); M = random.randint(1, 4)
        a = [random.randint(0, M) for _ in range(m)]; b = [random.randint(0, min(k, M)) for k in range(m)]; c = [random.randint(1, M+1) for _ in range(m)]
        tot += 1
        A, B, C, ok = run(a, b, c, 300)
        if not ok: continue
        A, B, C, ok = run(a, b, c, 3000)
        if not ok: continue
        alive += 1
        if A[-1] < 12 or C[-1] < 12: continue
        D = [k-B[k] for k in range(len(B))]
        key = (rough(A), rough(C), rough(D))
        rec = (sum(key), key, miss(A), miss(C), miss(D), (A[-1], B[-1], C[-1]), a, b, c)
        sig = (key, rec[5])
        if sig not in best: best[sig] = rec
    print(tot, alive, len(best))
    for r in sorted(best.values())[:14]: print(*r)
    print('by misses')
    for r in sorted(best.values(), key=lambda r: r[2][0]+r[3][0]+r[4][0])[:8]: print(*r)
