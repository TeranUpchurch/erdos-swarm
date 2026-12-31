"""Check adaptive prefix routing and prescribed subsums with exact counts."""
from collections import Counter
from random import Random

from check_lift import assign
from check_projection import smooth


def add(n, A, B):
    return {(a+b) % n for a in A for b in B}


def layers(n, X, S):
    ans = [X]
    seen = X.copy()
    while diff := add(n, ans[-1], S)-seen:
        seen |= diff
        ans.append(diff)
    return ans


def check_new_sums(n, X, S, T, stats):
    assert all(2*t % n in S for t in T)
    L = layers(n, X, S)
    if len(L) < 3:
        return
    E = L[1]
    Y = X | E
    prev = {0}
    for j in range(1, len(L)-1):
        sums = add(n,prev,T)
        targets = {w:{(w-y)%n for y in Y} & sums for w in L[j+1]}
        for v in L[j]:
            A = {(v-x)%n for x in X} & sums
            B = {(v-e)%n for e in E} & prev
            for t in T:
                w = (v+t) % n
                if w in targets:
                    new = {(g+t)%n for g in B}
                    assert not (new & A) and len(new) == len(B)
                    assert new | A <= targets[w]
                    assert all((w-h) % n in E for h in A)
                    stats["edges"] += 1
                    stats["depth"] = max(stats["depth"],j)
                    stats["nonempty"] += int(bool(A and B))
        prev = sums


def run(n, X, S, rng, stats):
    L = layers(n,X,S)
    if len(L) < 3:
        return
    cap = (len(L[1])+len(X)-1)//len(X)
    while not (sol := assign(n,X,L[1],S,S,cap)):
        cap += 1
    matching = sol[2]
    stats["graphs"] += 1
    check_new_sums(n,X,S,{s for s in S if (2*s)%n in S},stats)
    steps = sorted(S)
    for rep in range(4):
        order = {}
        def word(v,j):
            seq = ()
            while j:
                if seq not in order:
                    order[seq] = rng.sample(steps,len(steps))
                s = next(s for s in order[seq] if (v-s) % n in L[j-1])
                seq += (s,)
                v = (v-s) % n
                j -= 1
            return seq
        labels = [{v:word(v,j) for v in level} for j,level in enumerate(L)]
        for j in range(2,len(L)):
            load = Counter()
            for v,w in labels[j].items():
                h = sum(w[:-1]) % n
                e = (v-h) % n
                y = (matching[e]+h) % n
                assert labels[j-1][y] == w[:-1]
                load[y] += 1
                assert load[y] <= cap
                stats["routes"] += 1

    balls = [{0}]
    for _ in L:
        balls.append(add(n,balls[-1],S))
    for m in range(1,len(L)-1):
        # Compute counts for every attainable union when the group is small.
        for j in range(m+1,len(L)):
            hits = [{},{}]
            for h in balls[m]:
                hits[0][h] = L[m] & add(n,X,{h})
                hits[1][h] = L[j] & add(n,hits[0][h],balls[j-m])
            if n <= 16:
                pairs = {(frozenset(),frozenset())}
                for h in balls[m]:
                    pairs |= {(A|hits[0][h],B|hits[1][h]) for A,B in pairs}
            else:
                pool = sorted(balls[m])
                pairs = []
                for _ in range(12):
                    H = rng.sample(pool,rng.randrange(1,min(80,len(pool))+1))
                    pairs.append([set.union(*(table[h] for h in H)) for table in hits])
            for A,B in pairs:
                factor = cap**(j-m)
                assert 0 <= factor*len(A)-len(B) <= factor*len(L[m])-len(L[j])
                stats["unions"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    rng, stats = Random(1146), Counter()
    for bits in range(64):
        S = {0,1} | {j+2 for j in range(6) if (bits >> j) & 1}
        for w in range(1,256,2):
            run(8,{j for j in range(8) if (w >> j) & 1},S,rng,stats)
    for k in range(4,10):
        n = 1 << k
        for sz in [1,2,4,8,n//4]:
            run(n,set(rng.sample(range(n),sz)),smooth(k,k),rng,stats)
    for k in range(5,15):
        n = 1 << k
        S = smooth(k,k)
        for a in (1,2,6):
            check_new_sums(n, {0}, S, {s for s in S if 2*s <= n and s%a == 0},stats)
    print(dict(stats))
