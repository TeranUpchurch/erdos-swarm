"""Exact trimmed supply and insertion checks. Desktop Codex, 2026-12-31."""
from fractions import Fraction as F
from check_power_unions import minimum, shift
from check_selected_overlap import g


def check(n, steps):
    mu, pairs = minimum(n, steps)
    count = trimmed = 0
    for l in (2, 4, 8):
        if l >= n:
            break
        T = tuple(s for s in steps if s % l == 0)
        a = minimum(n//l, tuple(s//l for s in T))[0]
        if a == 0:
            continue
        a = F(1) if a is None else min(F(1), a)
        masks = [sum(1 << i for i in range(j, n, l)) for j in range(l)]
        unit = F(l, n)
        for X, Y in pairs:
            for tau in (F(1, 8), F(1, 2)):
                xp, yp = X, Y
                costs = []
                for mask in masks:
                    p, q = (unit*(mask & w).bit_count() for w in (X, Y))
                    e = q-p
                    eta = q-g(a, p)
                    K = min((1+a)/(1+a*p), (1+a)/(1+a*p)**2+a*e/(1+a*p))
                    costs.append(K+tau)
                    E = mask & (Y ^ X)
                    U = E
                    best = remove = pred = 0
                    while U:
                        V = U
                        for t in T:
                            V |= shift(U, n-t, n)
                        V &= X
                        score = U.bit_count()-(K+tau)*V.bit_count()
                        if score > best:
                            best, remove, pred = score, U, V
                        U = (U-1) & E
                    assert unit*pred.bit_count()*tau <= eta
                    assert unit*remove.bit_count()*tau <= 3*eta
                    xp &= ~pred
                    yp &= ~remove
                trimmed += yp != Y
                A, B = X, Y
                for s in T + tuple(s for s in steps if s not in T):
                    add, out = shift(xp, s, n), shift(yp, s, n)
                    inp = shift(add & ~A, n-s, n)
                    ret = shift(out & ~B, n-s, n)
                    for m, cost in zip(masks, costs):
                        assert (m & ret).bit_count() <= cost*(m & inp).bit_count()
                    A |= add
                    B |= out
                y = F(Y.bit_count(), n)
                assert F(B.bit_count(), n) >= g(mu, F(yp.bit_count(), n))
                count += 1
    return count, trimmed


def clipped_test():
    from decimal import Decimal as D, localcontext
    from check_boolean_profiles import moments
    with localcontext() as ctx:
        ctx.prec = 120
        for exponent in (12, 16, 20):
            c = D(10)**(-exponent)
            a = c
            h = c*c.sqrt()/2
            x = moments(h, c, 2)[1]
            _, y, V = moments((1+a)*h, g(a, c), 2)
            eps = y-x
            mu = eps/(x*(1-y))
            # K = 1+a-a*(2+a)*q/(1+a), E[pq]=x-eps/a.
            cost = (1+a)*eps-a*(2+a)/(1+a)*(V-x+eps/a)
            ratio = (cost-(g(mu, y)-y))/(a*a*c*c)
            print("clipped residual", exponent, float(ratio))
            assert abs(ratio+D(".25")) < D(".001")


if __name__ == "__main__":
    clipped_test()
    cases = [check(8, tuple(h for h in range(1, 8) if mask >> h & 1))
             for mask in range(2, 256, 2)]
    cases.extend(check(16, s) for s in ((1, 2, 4, 8), (1, 2, 3, 4, 6, 8, 9, 12)))
    print(sum(c for c, _ in cases), "cases,", sum(d for _, d in cases), "nonempty trims")
