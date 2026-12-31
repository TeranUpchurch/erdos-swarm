"""High precision scalar layer regression, desktop Codex, 2026-12-31."""
from decimal import Decimal as D, localcontext


def F(s):
    if not s:
        return D(".5")
    b = s.exp()
    return b*(b-1-s)/(b-1)**2


def check(t):
    mu = F(t)/(1-F(t))-1
    a = t.exp()-1
    assert mu < a
    if t < D(".001"):
        assert abs(((1+mu).ln()-2*t/3)/t**3-1/D(405)) < D("1e-8")
    count = 0
    for first in (0, -1):
        x, y = F(first*t), F((first+1)*t)
        R, Rp = 1+mu*(1-y), 1+mu*x
        prev = y-x
        for n in range(1, 257):
            u, v = F((n+first)*t), F((n+first+1)*t)
            assert v-u+ D("1e-58") >= mu*u*(1-v)
            assert v-u <= prev+D("1e-58")
            A, B = u-x, v-y
            assert abs(Rp*B-R*A) <= mu*A*B+D("1e-58")
            prev = v-u
            count += 1
    return count


if __name__ == "__main__":
    with localcontext() as ctx:
        ctx.prec = 90
        print(sum(check(D(t)) for t in ("1e-6", ".0001", ".01", ".03", ".1", ".3")),
              "layer comparisons passed")
