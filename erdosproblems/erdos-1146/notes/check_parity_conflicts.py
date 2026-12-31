"""Check the parity obstruction and uniform reflection routing."""
from collections import Counter


def test(k, stats):
    M = 2**k
    R,P = M//16,M//64
    I = range(-P//2,P//2)
    S = {2**a*3**b for a in range(k+1) for b in range(k+1) if 2**a*3**b<=2*M}
    for t in range(-2*R,2*R+1):
        u = 2*M+5+6*t
        assert 0<u<4*M and u-2*M not in S | {0}
        stats["sums"] += 1
    def pts(z):
        return {z,-z,z+1,-z-1,z+P}
    for z in I:
        for s in S:
            if s>P:
                continue
            path = [z,-z,z+1,-z-1,z+s]
            y = z+s
            if y not in I:
                y -= P
                path += [-y-1,y+1,-y,y]
                stats["wraps"] += 1
            assert y in I and set(path)<=pts(z)|pts(y)
            assert all(abs(i)<=R for i in path)
            for a,b in zip(path,path[1:]):
                assert 3*(a+b+1) in S
                assert (M//2+1+3*a)+(M//2+1+3*b)+1==M+3*(a+b+1)
                stats["edges"] += 1
            stats["paths"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    stats = Counter()
    for k in range(8,17):
        test(k,stats)
    print(dict(stats))
