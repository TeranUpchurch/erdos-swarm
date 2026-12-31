"""Direct and Fourier energy identities, desktop Codex, 2026-12-31."""
from cmath import exp, pi
from random import Random


def check(n, rng):
    labels = [i for i in (1, 2, 3, 4, 6, 8, 9, 12, 16, 18) if i < n]
    weights = [rng.random() for s in labels]
    p = [x/sum(weights) for x in weights]
    f = [rng.random() for i in range(n)]
    roots = [exp(2j*pi*k/n) for k in range(n)]
    q = [sum(w*abs(1-roots[s*k % n])**2 for s, w in zip(labels, p)) for k in range(n)]
    hat = [sum(y*roots[-k*i % n] for i, y in enumerate(f))/n for k in range(n)]
    def spectral(t):
        weights = [abs(x)**2*exp(-t*y).real for x, y in zip(hat[1:], q[1:])]
        return [sum(w*y**j for w, y in zip(weights, q[1:])) for j in range(3)]

    variance, initial, _ = spectral(0)
    lo, hi = 0., 1.
    while spectral(hi)[0] > variance/2:
        hi *= 2
    for _ in range(60):
        mid = (lo+hi)/2
        if spectral(mid)[0] > variance/2:
            lo = mid
        else:
            hi = mid
    last, E, mixed = spectral(hi)
    assert abs(last-variance/2) < 1e-12
    assert mixed*variance <= 2*E*(initial-E)+1e-12

    def state(t):
        a = [x*exp(-t*y/2) for x, y in zip(hat, q)]
        return [sum(x*roots[k*i % n] for k, x in enumerate(a)).real for i in range(n)]

    def energy(g):
        return sum(w*sum((g[(i+s) % n]-g[i])**2 for i in range(n))/n
                   for s, w in zip(labels, p))

    for t in (.01, .4, 2.):
        g = state(t)
        M = sum(w*energy([g[(i+s) % n]-g[i] for i in range(n)])
                for s, w in zip(labels, p))
        Qg = [sum(w*(2*g[i]-g[(i+s) % n]-g[(i-s) % n])
                  for s, w in zip(labels, p)) for i in range(n)]
        assert abs(M-sum(x*x for x in Qg)/n) < 1e-11
        h = 1e-5
        left, right = state(t-h), state(t+h)
        assert abs((energy(left)-energy(right))/(2*h)-M) < 1e-8
        assert abs(sum(x*x-y*y for x, y in zip(left, right))/(2*h*n)-energy(g)) < 1e-8
        assert min(g) >= min(f)-1e-12 and max(g) <= max(f)+1e-12


if __name__ == "__main__":
    rng = Random(1146)
    for n in (8, 16, 32, 64):
        for _ in range(10):
            check(n, rng)
    print("120 smoothing comparisons and 40 half-variance tests passed")
