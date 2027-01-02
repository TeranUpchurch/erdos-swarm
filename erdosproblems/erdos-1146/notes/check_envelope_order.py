"""Exact tests for envelope-order.md, desktop Codex 2027-01-02."""
from check_one_pass import F, Counter, maxima, smooth, project


def check(f, labels, stats):
    n = len(f)
    bounds = [max(f[(i+d)%n]-f[i] for i in range(n)) for d in range(n)]
    choices = [[d for d in range(n) if f[(i+d)%n]-f[i]==bounds[d]] for i in range(n)]
    v = [F(-x) for x in f]
    for s in labels:
        z = project(v,f,s)
        for score in ([0]*n, [(i*3)%7-3 for i in range(n)]):
            def val(w,i,d):
                return w[i]-w[(i+d)%n]+score[d]
            a,b = [],[0]*n
            for i in range(n):
                d = max(choices[i],key=lambda j:val(z,i,j))
                a.append(max(0,val(z,i,d)))
                b[(i+d)%n] += a[-1]
            for i in range(n):
                j = (i+s)%n
                if f[j]==f[i]+1 and z[i]==z[j]:
                    assert a[i]>=a[j] and b[i]<=b[j]
                    stats['flat'] += 1
            before = sum(max(0,max(val(v,i,d) for d in choices[i]))**2 for i in range(n))
            assert sum(x*x for x in a)<=before
            stats['projections'] += 1
        v = z


if __name__=='__main__':
    stats = Counter()
    for n in (4,8,16):
        S = smooth(n)-{n}
        for f in maxima(n,S)[1]:
            L = sorted(S-{0})
            for i in range(len(L)):
                check(f,L[i:]+L[:i],stats)
    print(stats)
