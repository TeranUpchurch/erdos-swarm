"""Numerical positive-gap test only. See fiber-skew.md for proof.
Desktop Codex, 2026-12-31.
"""
from decimal import Decimal as D, localcontext


def check(a, n):
    x = D(1)/4
    v = x*(1-x)
    variance = D(1)/192
    expected = (1-2*x)*variance*(1+variance/v)
    sigma = a**3
    rows = []
    for i in range(n):
        p = D(1)/8+(D(i)+D(".5"))/(4*n)
        q = (1+a)*p/(1+a*p)+sigma
        rows.append((p, q))
    y = sum(q for p, q in rows)/n
    mu = (y-x)/(x*(1-y))
    assert 0 < mu < a
    for sign in (1, -1):
        out = y if sign == 1 else 1-x
        rate = (1+mu*(1-out))/(1+mu*out)
        gap = pos = D(0)
        for p, q in rows:
            e = q-p
            t = p if sign == 1 else 1-q
            K = min((1+a)/(1+a*t), (1+a)/(1+a*t)**2+a*e/(1+a*t))
            delta = (rate-K)*e
            gap += delta/n
            pos += max(D(0), delta)/n
        assert abs(sign*gap/a**2-expected) < D("1e-7")
        if sign == 1:
            assert gap > 0 and gap**2 > 24*pos*sigma
            print(n, a, "normalized gap", float(gap/a**2),
                  "violation factor", float(gap**2/(24*pos*sigma)))


if __name__ == "__main__":
    with localcontext() as ctx:
        ctx.prec = 60
        for power in (8, 10):
            for samples in (512, 4096):
                check(D(10)**(-power), samples)
