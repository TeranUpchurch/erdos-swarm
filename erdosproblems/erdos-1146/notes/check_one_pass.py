"""Exact checks for one-pass.md, desktop Codex 2027-01-02."""
from fractions import Fraction as F
from collections import Counter
from check_tight_flow import maxima, smooth


def project(v, f, s):
    n = len(v)
    result = [None]*n
    for i in range(n):
        if f[i] == f[(i-s)%n]+1:
            continue
        blocks = []
        while True:
            blocks.append(([i],v[i]))
            while len(blocks)>1:
                A,a = blocks[-2]
                B,b = blocks[-1]
                if a/len(A) <= b/len(B):
                    break
                blocks[-2:] = [(A+B,a+b)]
            j = (i+s)%n
            if f[j]!=f[i]+1:
                break
            i = j
        for A,a in blocks:
            for x in A:
                result[x] = a/len(A)
    assert None not in result and sum(result)==sum(v)
    return result


def check(f, labels, stats):
    n = len(f)
    B = []
    for d in range(1,n):
        bound = max(f[(i+d)%n]-f[i] for i in range(n))
        if bound:
            B.append([(i,(i+d)%n) for i in range(n) if f[(i+d)%n]-f[i]==bound])
    h = [t-F(sum(f),n) for t in f]
    V = sum(x*x for x in h)
    v = [-x for x in h]
    total = 0
    for s in labels:
        z = project(v,f,s)
        work = sum(x*(y-t) for x,y,t in zip(h,z,v))
        assert work >= 0
        total += work
        for E in B:
            before = sorted((v[i]-v[j] for i,j in E),reverse=True)
            after = sorted((z[i]-z[j] for i,j in E),reverse=True)
            a = b = 0
            for x,y in zip(before,after):
                a += x
                b += y
                assert b<=a
            stats['displacement tests'] += 1
        v = z
    assert V <= total <= 2*V
    assert all(v[i]<=v[(i+s)%n] for i in range(n) for s in labels
               if f[(i+s)%n]==f[i]+1)
    stats['schedules'] += 1


if __name__ == '__main__':
    stats = Counter()
    for n in (4,8,16):
        S = smooth(n)-{n}
        for f in maxima(n,S)[1]:
            labels = sorted(S-{0})
            for j in range(len(labels)):
                check(f,labels[j:]+labels[:j],stats)
                check(f,list(reversed(labels[j:]+labels[:j])),stats)
    print(stats)
