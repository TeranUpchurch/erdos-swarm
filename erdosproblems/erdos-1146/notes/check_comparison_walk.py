"""Exact small walk construction for comparison-walk.md, desktop Codex 2027-01-01."""
from itertools import product


def relation(steps, m):
    seen = {0: 0}
    for j, s in enumerate(steps[1:], 1):
        for r, bits in list(seen.items()):
            z = (r+s-steps[0]) % m
            nxt = bits | (1 << j)
            if z in seen:
                other = seen[z]
                walk = []
                for i, t in enumerate(steps[1:], 1):
                    sign = ((nxt >> i) & 1) - ((other >> i) & 1)
                    if sign:
                        walk.extend([t, -steps[0]] if sign > 0 else [steps[0], -t])
                return walk
            seen[z] = nxt
    raise AssertionError('missing collision')


def check(b, d):
    B, m, L = 1 << b, 1 << (b*d), b*d+1
    N = 1 << (m*3**((L+1)*B//4)).bit_length()
    count = 0
    for i in range(d):
        P = B**i
        for delta in range(1, B, 8):
            a = next(a for a in range(B//4) if pow(3, a, B) == delta)
            steps = [P*3**(a+j*B//4) for j in range(L+1)]
            assert sum(steps) < N
            walk = relation(steps, m)
            assert 0 < abs(sum(walk)) < N and sum(walk) % m == 0
            assert len(walk) <= 2*L
            x = 0
            for j, s in enumerate(walk):
                assert abs(s) in steps and (s > 0) == (j % 2 == 0)
                x += s
                assert x % (P*B) == (P*delta if j % 2 == 0 else 0)
            count += 1
    return count


if __name__ == '__main__':
    print(sum(check(b, d) for b, d in product(range(3, 9), range(1, 6)) if b*d <= 20))
