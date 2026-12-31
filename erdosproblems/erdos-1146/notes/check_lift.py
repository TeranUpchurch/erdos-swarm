"""Exact tests of the min-cost lifting lemma, independent of asymptotic estimates."""
from collections import Counter, defaultdict

from check_projection import smooth


def assign(n, X, E, S, T, capacity):
    # Integral transportation with edge costs zero and one.
    # Successive shortest augmentations and then solve dual inequalities
    # from scratch by repeated relaxation.
    assert X.isdisjoint(E)
    vertices = len(X)+len(E)
    choices = {e: [(e-s) % n for s in sorted(S) if (e-s) % n in X] for e in E}

    def cost(e, u):
        return int((e-u) % n not in T)

    match = {}
    used = defaultdict(set)
    for start in sorted(E):
        dist, prev = {start: 0}, {}
        for _ in range(vertices):
            change = False
            for v in list(dist):
                for u in (choices[v] if v in E else used[v]):
                    w = cost(v, u) if v in E else -cost(u, v)
                    if dist[v]+w < dist.get(u,vertices+1):
                        dist[u],prev[u] = dist[v]+w,v
                        change = True
            if not change:
                break
        else:
            raise AssertionError("negative residual cycle")
        room = [u for u in X if u in dist and len(used[u]) < capacity]
        if not room:
            return None
        u = min(room, key=lambda j:(dist[j],j))
        while True:
            v = prev[u]
            match[v] = u
            used[u].add(v)
            if v == start:
                break
            u = prev[v]
            used[u].remove(v)

    b = {u:0 for u in X}
    for _ in range(vertices):
        change = False
        for e,u in match.items():
            for j in choices[e]:
                val = b[u]+cost(e,u)-cost(e,j)
                if val > b[j]:
                    b[j] = val
                    change = True
        if not change:
            break
    else:
        raise AssertionError("dual infeasible")
    a = {e: b[u]+cost(e,u) for e,u in match.items()}
    for e in E:
        assert a[e] == min(b[j]+cost(e,j) for j in choices[e])
    for j in X:
        assert b[j] == 0 or len(used[j]) == capacity
    assert sum(a.values())-capacity*sum(b.values()) == sum(cost(e,u) for e,u in match.items())
    return a, b, match


def check(n, X, S, T, stats):
    def add(U):
        return {(u+s) % n for u in U for s in S}

    E = add(X)-X
    if not E:
        return
    for cap in range((len(E)+len(X)-1)//len(X),len(E)+1):
        answer = assign(n, X, E, S, T, cap)
        if answer is not None:
            break
    a,b,match = answer
    stats['cases'] += 1
    stats['priced'] += int(any(b.values()))
    stats['nonempty_exception'] += int(any(a.values()))
    P, steps, layer = X, {0}, E
    endpoints = {e: e for e in E}
    while True:
        P = P | layer
        outer = add(P)-P
        if not outer:
            break
        steps = add(steps)
        load, origin = Counter(), {}
        previous = endpoints
        endpoints = {}
        for v in outer:
            h = min((h for h in steps if (v-h) % n in E), key=lambda h:(a[(v-h)%n],h))
            e = (v-h) % n
            y = (match[e]+h) % n
            assert y in layer
            assert h == min((j for j in steps if (y-j)%n in X), key=lambda j:(b[(y-j)%n],j))
            assert origin.setdefault(y,h) == h
            load[y] += 1
            assert load[y] <= cap
            endpoints[v] = previous[y]
            if (v-y) % n not in T:
                stats['excluded_edge'] += 1
                # Check ALL possible endpoints, not just the chosen one.
                assert all(a[f]>0 for f in E if (v-f)%n in steps)
                assert a[endpoints[v]]>0
            stats['lifted'] += 1
        layer = outer


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions required")
    stats = Counter()
    for k in range(4,10):
        n = 1 << k
        S = smooth(k,k)
        for X in [{0},set(range(n//8)),set(range(0,n,16)),set(range(n//4,n//3))]:
            for q in [1,2,4]:
                check(n, X, S, {s for s in S if s <= n//2 and s%q == 0}, stats)
    # All eight-element cyclic test graphs with 0,1 included and X containing 0.
    for bits in range(64):
        S = {0,1} | {i+2 for i in range(6) if bits >> i & 1}
        for word in range(1,256,2):
            X = {i for i in range(8) if word >> i & 1}
            check(8,X,S,{s for s in S if s<=4},stats)
    print(dict(stats))
    assert stats['priced'] and stats['excluded_edge']
