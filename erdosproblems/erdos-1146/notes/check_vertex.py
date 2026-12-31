"""Finite checks of incoming-gradient bounds and frequency windows."""
from cmath import exp, pi
from math import sin, isclose
from random import Random
from check_progressions import smooth


def dist_f(n, seeds):
    dist = [n]*n
    queue = sorted(set(seeds))
    for z in queue:
        dist[z] = 0
    for a in queue:
        for s in smooth(n):
            b = (a+s) % n
            if dist[b] > dist[a]+1:
                dist[b] = dist[a]+1
                queue.append(b)
    return dist


def var(v):
    return sum(t*t for t in v)/len(v) - (sum(v)/len(v))**2


def kernel(n, x):
    if abs(x-round(x)) < 1e-10:
        return 1.0
    return (sin(pi*n*x)/(n*sin(pi*x)))**2


def fourier_power(v):
    n = len(v)
    roots = [exp(-2j*pi*j/n) for j in range(n)]
    return [abs(sum(z*roots[j*i % n] for i,z in enumerate(v))/n)**2
            for j in range(n)]


def check(f, pwr, m, l, r, j):
    n = len(f)
    increments = 0
    total = 0
    for w in range(n):
        def value(i, a):
            return f[(w+m*(i+l*a)) % n]
        g = [sum(value(i,a) for a in range(r)) for i in range(l)]
        e = [r+sum(abs(value(i,a+r)-value(i,a)) for a in range(j))
             for i in range(l)]
        for s in smooth(j*l):
            for i in range(l):
                assert g[i]-g[(i-s) % l] <= e[i]
                increments += 1
        total += var(g)/(r*r)
    predicted = 0
    seen = 0
    for a, power in enumerate(pwr):
        x = a*m/n
        response = kernel(r,l*x)*(1-kernel(l,x))
        predicted += power*response
        num = round(l*x)
        if num % l and 4*r*abs(m*a*l-num*n) <= n:
            assert response >= 4/(pi*pi)*(1-4/9)-1e-10
            seen += 1
    assert isclose(predicted,total/n,rel_tol=1e-8,abs_tol=1e-8)
    return increments,seen


def real_check(f,pwr,l,d):
    n = len(f)
    seen = 0
    for a in range(1,(1 << d)+1):
        terms = [exp(-2j*pi*a*j/l) for j in range(l)]
        avg = sum(abs(sum(terms[j]*f[(i+j) % n] for j in range(l))/l)**2
                  for i in range(n))/n
        expected = sum(z*kernel(l,b/n-a/l) for b,z in enumerate(pwr))
        assert isclose(avg,expected,rel_tol=1e-8,abs_tol=1e-8)
        seen += 1
    return seen


def main():
    rand = Random(1146)
    trials = edges = near = real = 0
    for k in range(5,9):
        n = 1 << k
        for seeds in ([0], rand.sample(range(n),3), rand.sample(range(n),7)):
            f = dist_f(n, seeds)
            pwr = fourier_power(f)
            opts = [(m,l,1 << b,1 << (b//2)) for l in (2,3,4,8,9,16,27)
                    for b in range(1,k) for m in smooth(n//(l << b)) if m]
            for opt in rand.sample(opts, min(25,len(opts))):
                i,s = check(f,pwr,*opt)
                trials += 1
                edges += i
                near += s
            for t in range(5,k+1):
                real += real_check(f,pwr,1 << t,t-4)
    print(trials,"progressions,",edges,"increments,",near,"prime window frequencies,",real,"real coefficients")


if __name__ == "__main__":
    main()
