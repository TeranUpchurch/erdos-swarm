"""Exact global maximizers and insertion checks, desktop Codex, 2026-12-31."""
from fractions import Fraction as F
from check_power_unions import minimum, shift
from check_selected_overlap import g


def test(n, steps, X, Y, mu, l, a):
    T = [s for s in steps if s % l == 0]
    masks = [sum(1 << i for i in range(j, n, l)) for j in range(l)]

    def mass(w, weights):
        return sum(t*(w & m).bit_count() for m, t in zip(masks, weights))/n

    def density(w):
        return F(w.bit_count(), n)

    x, y = density(X), density(Y)
    rate = (g(mu, y)-y)/(y-x)
    E = Y ^ X
    K = []
    sigma = F(0)
    for mask in masks:
        p, q = (l*density(w & mask) for w in (X, Y))
        sigma += (q-g(a, p))/l
        K.append(min((1+a)/(1+a*p), (1+a)/(1+a*p)**2+a*(q-p)/(1+a*p)))
    r = [max(rate-k, F(0)) for k in K]
    M = max(1, mu, a)
    P = mass(E, r)
    gap = rate*density(E)-mass(E, K)
    assert max(gap, 0)**2 <= 4*(1+5*M)*P*sigma
    theta = gap/(2*P) if gap > 0 else F(1, 3)
    C = [k+theta*t for k, t in zip(K, r)]
    best = U = V = 0
    W = E
    while W:
        H = 0
        for s in steps:
            H |= shift(W, n-s, n)
        H &= X
        score = density(W)-mass(H, C)
        if score > best:
            best, U, V = score, W, H
        W = (W-1) & E
    assert theta*mass(V, r) <= sigma
    xp, yp = X ^ V, Y ^ U
    A, B = X, Y
    for group in (T, [s for s in steps if s % l]):
        for s in group:
            add, out = shift(xp, s, n), shift(yp, s, n)
            assert add & ~yp == 0
            assert density(out & ~B) <= mass(shift(add & ~A, n-s, n), C)
            A |= add
            B |= out
        assert density(yp & ~A) <= sigma
    assert rate*density(E ^ U) <= density(B)-y <= mass(E ^ U, C)+2*M*sigma
    return int(U != 0), int(gap > 0), int(max(mu, a) <= 1 and mu <= a)


def cases(n, steps):
    mu, pairs = minimum(n, steps)
    if not mu:
        return
    for l in (2, 4, 8):
        if l >= n:
            continue
        a = minimum(n//l, tuple(s//l for s in steps if s % l == 0))[0]
        if a == 0:
            continue
        for X, Y in pairs:
            yield test(n, steps, X, Y, mu, l, a or F(8))


if __name__ == "__main__":
    rows = []
    for mask in range(2, 256, 2):
        rows.extend(cases(8, tuple(s for s in range(1, 8) if mask >> s & 1)))
    for steps in ((1, 2), (1, 2, 4, 8), (1, 2, 3, 4, 6, 8, 9, 12)):
        rows.extend(cases(16, steps))
    print(len(rows), "cases. Nonempty trims, positive gaps, small parameters:",
          *map(sum, zip(*rows)))
