"""Integer checks of the finite transport identities. No asymptotic inference."""
from collections import deque
from fractions import Fraction as Q
from itertools import combinations

from check_projection import smooth, expand


def check_entrance(n, X, S, mu, R, R2):
    def plus(A,B):
        return {(a+b) % n for a in A for b in B}

    def phi(A,B):
        return R2*Q(len(B)-len(Y),n)-R*Q(len(A)-len(X),n)

    Y = plus(X,S)
    E = Y-X
    balls = [{0}]
    while len(balls[-1]) < n:
        balls.append(plus(balls[-1],S))
    P = [plus(X,b) for b in balls]
    P.extend([P[-1],P[-1]])
    tests = 0
    for size in range(1,len(S)):
        for H in combinations(sorted(S-{0}),size):
            ell = next(i for i,b in enumerate(balls) if any((-h)%n in b for h in H))
            D = [None] + [plus(P[i],H) for i in range(ell+2)]
            misses = [None]+[Q(len(P[i]-D[i]),n) for i in range(1,ell+3)]
            assert X <= D[ell+1]
            for i in range(1,ell+1):
                f = phi(D[i],D[i+1])
                u = Q(len(D[i])-len(P[i-1]),n)
                v = Q(len(D[i+1])-len(P[i]),n)
                assert f <= phi(P[i-1],P[i]) + mu*u*v
                assert f-phi(P[i],P[i+1]) == R*misses[i]-R2*misses[i+1]
            assert misses[ell+1] <= Q(len(E-D[1]),n)*sum(R**j for j in range(ell+1))
            tests += 1
    return tests


def check_layers(n, X, S, eps, mu, R, R2):
    def neighborhood(U):
        return {(u+s) % n for u in U for s in S}

    def phi(P, Qset):
        return R2*(Q(len(Qset)-len(X), n)-eps)-R*Q(len(P)-len(X), n)

    P = X
    W = neighborhood(P)
    products = total = Q(0)
    while P != W:
        D = sorted(W-P)
        Z = neighborhood(W)
        l0, l1 = Q(len(D),n), Q(len(Z-W),n)
        first, last = phi(P,W), phi(W,Z)
        assert abs(first) <= mu*Q(len(P)-len(X), n)*(Q(len(W)-len(X), n)-eps)
        cap = first-last+mu*l0*l1
        assert cap >= 0
        total += cap
        products += mu*l0*l1
        assert total == products-last
        for bits in range(1 << len(D)):
            U = {v for i,v in enumerate(D) if (bits >> i) & 1}
            N = neighborhood(U)-W
            u, v = Q(len(U),n), Q(len(N),n)
            assert last-phi(P|U,W|N) <= mu*(l0-u)*(l1-v)
            assert R*u-R2*v <= cap
        P,W = W,Z


def pair(n, steps):
    # Translation lets us demand 0 in X. For fixed X use the maximal Z.
    best = None
    for mask in range(1, (1 << n)-1, 2):
        y = expand(mask, steps, n)
        u = mask.bit_count()
        v = n-y.bit_count()
        if v:
            value = Q(n*(n-u-v), u*v)
            if best is None or value < best[0]:
                best = (value, {i for i in range(n) if mask >> i & 1})
    return best


def transport(n, X, Y, steps, restricted):
    # Source to Y to X to sink. Use |X| as one unit of capacity.
    src, sink = 2*n, 2*n+1
    edge = [dict() for _ in range(2*n+2)]

    def connect(i, j, cap):
        edge[i][j] = cap
        edge[j][i] = 0

    for u in X:
        connect(n+u, sink, len(Y))
    for y in Y:
        connect(src, y, len(X))
        for s in steps:
            u = (y-s) % n
            if u in X and (not restricted or y in X or s <= n//2):
                connect(y, n+u, len(X))

    while True:
        prev = {src: None}
        queue = deque([src])
        while queue and sink not in prev:
            i = queue.popleft()
            for j, amt in edge[i].items():
                if amt and j not in prev:
                    prev[j] = i
                    queue.append(j)
        if sink not in prev:
            break
        i = sink
        path = []
        while i != src:
            path.append((prev[i], i))
            i = prev[i]
        flow = min(edge[i][j] for i,j in path)
        for i,j in path:
            edge[i][j] -= flow
            edge[j][i] += flow
    return [(y,u,f) for u in X for y,f in edge[n+u].items() if y < n and f]


def verify(n, X, S, record):
    Y = {(u+s) % n for u in X for s in S}
    E = Y-X
    Z = set(range(n))-Y
    x, z, eps = (Q(len(H), n) for H in (X,Z,E))
    mu = eps/(x*z)
    R, R2 = 1+mu*z, 1+mu*x
    check_layers(n, X, S, eps, mu, R, R2)
    check_layers(n, Z, {(-s) % n for s in S}, eps, mu, R2, R)
    tests = check_entrance(n, X, S, mu, R, R2)
    if n <= 16:
        # Enumerate distinct pairs of unions of translates, including shifts
        # outside S. All arithmetic in the inequality uses exact rationals.
        pairs = {(frozenset(),frozenset())}
        for h in range(n):
            U,V = (frozenset((i+h) % n for i in A) for A in (X,Y))
            pairs |= {(a|U,b|V) for a,b in pairs}
        for U,V in pairs:
            if U:
                a,b = Q(len(U)-len(X),n), Q(len(V)-len(Y),n)
                assert abs(R2*b-R*a) <= mu*a*b

        for bits in range(1 << len(E)):
            U = {v for i,v in enumerate(sorted(E)) if (bits >> i) & 1}
            for cap in ([n,n//2] if record else [n]):
                V = {(u+s) % n for u in U for s in S if s <= cap}-Y
                a,b = Q(len(U),n),Q(len(V),n)
                penalty = 0 if cap == n else 18*mu*eps**2
                assert R2*b-R*a >= -mu*a*b-penalty
    for restrict in [False, True]:
        pi = transport(n, X, Y, S, restrict)
        unit = Q(1, n*len(X))
        missing = Q(len(Y), n)-unit*sum(f for _,_,f in pi)
        assert missing >= 0
        if not restrict:
            assert not missing
        elif record:
            assert missing <= 6*mu*eps*eps
        for h in range(n):
            m, p = (Q(sum((i+h) % n not in A for i in A),n) for A in (X,Z))
            assert abs(R*m-R2*p) <= mu*m*p
            error = unit*sum(f for y,u,f in pi if (y+h) % n in Y and (u+h) % n not in X)
            assert abs(error-(R*m-p)) <= missing
            assert error <= mu*m+missing
            if (2*h) % n in S:
                used = unit*sum(f for y,u,f in pi if y in E and (y-u) % n == h)
                assert used <= error
    print("order", n, "shifts", len(S), "ratio", mu, "boundary", len(E), "entrance", tests)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    lowest = None
    for k in range(3,5):
        n = 1 << k
        S = smooth(k,k)
        mu, X = pair(n, S)
        verify(n, X, S, lowest is None or mu < lowest)
        lowest = min(lowest or mu, mu)
    # Additional small Cayley groups with a deck shift.
    for n in (8,16):
        for a in range(2,n//2):
            S = {0,1,a,n//2,n//2+1}
            mu, X = pair(n, S)
            small = pair(n//2, {s % (n//2) for s in S})
            verify(n, X, S, small is None or mu <= small[0])
    # An interval on a long cycle with only shift 1 has minimum ratio for
    # |X| and |Z| as equal as possible, since every boundary has size >= 1.
    # This exercises (1) at small mu without assuming the record hypotheses.
    verify(256, set(range(127)), {0,1}, False)
