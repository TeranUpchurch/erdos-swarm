"""Integer tests of the cyclic window projection, including multiple wraps."""
from functools import cache
from random import Random


@cache
def smooth(limit):
    vals = [0]
    a = 1
    while a <= limit:
        v = a
        while v <= limit:
            vals.append(v)
            v *= 3
        a *= 2
    return sorted(vals)


def project(x, y, m, lsize, periods, wraps):
    n = len(x)
    boundary = sum(y)-sum(x)
    sum_leak = stack_var = total_var = cuts = 0
    for w in range(n):
        def window(z, i, j=0):
            return sum(z[(w+m*(i+t*lsize)) % n] for t in range(j,j+periods))
        p = [window(x,i) for i in range(lsize)]
        q = [window(y,i) for i in range(lsize)]
        c = [max(window(y,i,j) for j in range(wraps+1)) for i in range(lsize)]
        for s in smooth(wraps*lsize):
            assert all(a <= c[(i+s) % lsize] for i,a in enumerate(p))
        sum_leak += sum(c)-sum(q)
        variance = sum(p)*(lsize*periods-sum(p))
        within = lsize*sum(a*(periods-a) for a in p)
        assert variance >= within
        stack_var += within
        total_var += variance
        for t in range(periods):
            b = sum(a>t for a in p)
            cuts += periods*b*(lsize-b)
    assert sum_leak <= wraps*lsize*boundary
    assert total_var-stack_var <= cuts
    assert stack_var <= (periods.bit_length()-1)*(lsize*periods)**2*boundary
    return sum_leak


def main():
    rand = Random(1146)
    total = leaking = multiple = 0
    for k in range(2, 8):
        n = 1 << k
        shifts = smooth(n)
        rows = [[(i-s)%n for s in shifts] for i in range(n)]
        for _ in range(12):
            # Include sparse examples to keep output from filling the circle.
            x = [0]*n
            for i in rand.sample(range(n), rand.choice((1,2,3,n//4))):
                x[i] = 1
            y = [int(any(x[j] for j in row)) for row in rows]
            options = [(m, 1 << ell, 1 << b, j)
                        for ell in range(1,k+1)
                        for b in range(k-ell+1)
                        for m in smooth(n >> (ell+b)) if m
                        for j in {1, 1 << b, max(1, (1 << b)//2)}]
            for opt in rand.sample(options, min(16,len(options))):
                leak = project(x,y,*opt)
                total += 1
                leaking += bool(leak)
                multiple += opt[-1] > 1
    print(total, "projections,", leaking, "with wrap loss,", multiple, "testing multiple wraps")


if __name__ == "__main__":
    main()
