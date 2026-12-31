"""Exact finite checks for projection.md. They cannot decide Erdős #1146."""

from fractions import Fraction as Q
from math import comb


def smooth(k, m):
    result = {0}
    for i in range(m + 1):
        h = 1 << i
        while h <= 1 << m:
            result.add(h % (1 << k))
            h *= 3
    return result


def expand(x, shifts, order):
    mask = (1 << order) - 1
    y = 0
    for s in shifts:
        y |= ((x << s) | (x >> (order - s))) & mask
    return y


def components():
    for k in range(2, 31):
        for m in (k, k + 1, 2*k):
            shifts = smooth(k, m)
            for r in range(1, k):
                q = 1 << (k-r)
                assert {s//q for s in shifts if s % q == 0} == smooth(r, m-k+r)
                assert {s % q for s in shifts} == smooth(k-r, m)


def coverage():
    for k in range(8, 85):
        d = k.bit_length()-1
        if (k-d) % 2:
            q = 1 << d
            shifts = smooth(k, k)
            pairs = {(u, v) for u in shifts if u <= (v := (5*q-u) % (1 << k)) and v in shifts}
            assert pairs == {(q,4*q), (2*q,3*q), (q//2,9*q//2)}
    for k in range(8, 2049):
        d = k.bit_length()-1
        q = 1 << d
        if k == q:
            assert (3**(q//4) << (d-1)) < 1 << k
            odds = {pow(3, j, q) for j in range(q//4)}
            assert odds | {-s % q for s in odds} == set(range(1, q, 2))
    # Check the inequalities before the small-mu assumption. For each X take
    # the maximal exterior and use a lower bound on the smaller problem.
    k, count = 4, 0
    order, q = 1 << k, 2
    shifts = smooth(k, k)
    vertical = {s for s in shifts if s % q == 0}
    mask = (1 << order)-1
    even = mask//3
    size = order//q
    for x in range(1, mask):
        z = mask ^ expand(x, shifts, order)
        if not z:
            continue
        count += 1
        e = mask ^ x ^ z
        hit = expand(x, vertical, order) & expand(z, {(-s) % order for s in vertical}, order)
        mu = min(Q(order*e.bit_count(), x.bit_count()*z.bit_count()), Q(1, size))
        slack = 0
        for c in (even, mask ^ even):
            xi, zi, ei = ((w & c).bit_count() for w in (x,z,e))
            rem = ei - mu*xi*zi/size
            assert rem >= 0
            slack += rem
            for u, ui in ((x, xi), (z, zi)):
                assert 2*abs(q*ui-u.bit_count()) <= 4*e.bit_count()
        assert (e & ~hit).bit_count() <= 2*slack
    return count


def layers():
    # Compute with integer counts. Each of D equiprobable layers has Q0 cosets.
    k, count = 4, 0
    order = 1 << k
    shifts = smooth(k, k)
    for r in range(1, k):
        D, Q0 = 1 << r, 1 << (k-r)
        subgroup = smooth(r, r)
        projection = smooth(k-r, k)
        masks = [sum(1 << (i+j*Q0) for j in range(D)) for i in range(Q0)]
        for x in range(1, (1 << order)-1):
            y = expand(x, shifts, order)
            p = [(x & mask).bit_count() for mask in masks]
            z = [(y & mask).bit_count() for mask in masks]
            for i in range(Q0):
                fiber = sum(((x >> (i+j*Q0)) & 1) << j for j in range(D))
                assert expand(fiber, subgroup, D).bit_count() <= z[i]
            total = var = gini = potential = 0
            for t in range(D):
                u = sum(1 << i for i in range(Q0) if p[i] > t)
                w = sum(1 << i for i in range(Q0) if z[i] > t)
                assert (expand(u, projection, Q0) & ~w) == 0
                b = u.bit_count()
                total += w.bit_count()-b
                var += (D*b-x.bit_count())**2
                gini += b*(Q0-b)
            for i in p:
                potential += sum(D*min(i,j)-i*j for j in p)
            assert total == y.bit_count()-x.bit_count()
            assert var == D*potential  # W = E F(p)
            assert D*gini + potential == x.bit_count()*(order-x.bit_count())
            count += 1
    return count


def model(k):
    s = (k-1).bit_length()
    powers = [1 << i for i in range(k)]
    shifts = {0, *powers} | {i+j for i in powers for j in powers if i < j}
    shifts.update(i*u for i in powers for u in range(1, 1 << s) if i*u < 1 << k)
    return shifts


def parity():
    # On the selected positions, clearing and setting bits above position zero
    # provides witnesses for both directions of the simultaneous coverage.
    for n in range(7, 16, 2):
        t = n//2
        for x in range(1 << n):
            if t < x.bit_count() <= t+2:
                clear = (x >> 1).bit_count()
                assert clear >= x.bit_count()-t
                assert n-1-clear >= t+3-x.bit_count()
    for k in range(9, 18):
        s = (k-1).bit_length()
        order = 1 << k
        shifts = model(k)
        assert {2*h for h in model(k-1)} <= shifts
        assert set(range(1 << s)) <= shifts
        bits = list(range(0, k, s))
        if len(bits) % 2 == 0:
            bits.pop()
        n = len(bits)
        t = n//2
        selected = sum(1 << i for i in bits)
        # Build the truth tables byte by byte, avoiding repeated large shifts.
        def table(limit):
            data = bytearray(order//8)
            for i in range(order):
                if (i & selected).bit_count() <= limit:
                    data[i//8] |= 1 << (i % 8)
            return int.from_bytes(data, 'little')

        x = table(t)
        y = expand(x, shifts, order)
        assert x.bit_count()*2 == order
        assert y == table(t+2) == expand(x, {h for h in shifts if h % 2 == 0}, order)
        even = (x & ((1 << order)-1)//3).bit_count()
        assert Q(2*even-x.bit_count(), order) == Q(comb(2*t, t), 1 << n)
        assert Q(y.bit_count()-x.bit_count(), order) == Q(comb(n,t+1)+comb(n,t+2), 1 << n)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to retain assertions")
    components()
    parity()
    print(f"Passed shift, model, {coverage()} exterior, and {layers()} set/subgroup checks.")
