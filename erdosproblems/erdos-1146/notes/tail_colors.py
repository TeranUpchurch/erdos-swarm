"""Find and independently check a coloring certificate for the forbidden-sum bound."""
from collections import deque
from random import Random


def compute(k, rounds=12):
    L=2**k
    P=L//2
    maximum=k*L//2
    generators={L}
    for a in range(k+1):
        s=1<<a
        while L+s<=2*maximum:
            generators.add(L+s)
            s*=3
    gamma=bytearray(2*maximum+1)
    gamma[0]=1
    for x in range(1,len(gamma)):
        if any(t<=x and gamma[x-t] for t in generators):
            gamma[x]=1
    offsets=[i-L for i in range(L,maximum+P+1) if gamma[i]]
    high=[x for x in range(maximum-P) if not gamma[L+2*x+1]]
    possible={x:[x-z for z in offsets if x-P<z<=x] for x in high}
    groups=[set() for i in range(P)]
    rng=Random(1146)
    left=set(high)
    def augment(start):
        prev={start:None}
        used=set()
        todo=deque([start])
        while todo:
            x=todo.popleft()
            for y in possible[x]:
                if y in used:
                    continue
                bad=[z for z in groups[y] if not gamma[L+x+z+1]]
                if not bad:
                    while True:
                        groups[y].add(x)
                        if x==start:
                            return True
                        old,prior=prev[x]
                        groups[prior].remove(x)
                        x,y=old,prior
                if len(bad)==1 and bad[0] not in prev:
                    used.add(y)
                    prev[bad[0]]=(x,y)
                    todo.append(bad[0])
        return False
    for i in range(rounds):
        if not left:
            break
        order=sorted(left)
        if i==0:
            order.sort(key=lambda x:len(possible[x]))
        else:
            rng.shuffle(order)
        for x in order:
            if augment(x):
                left.remove(x)
        print(L,i,len(left),flush=True)
        if left and i+1<rounds:
            for x in high:
                rng.shuffle(possible[x])
            for y in range(P):
                if groups[y] and rng.random()<0.12:
                    left.add(groups[y].pop())
    for y,group in enumerate(groups):
        assert all(gamma[L+x-y] for x in group)
        assert all(gamma[L+x+z+1] for x in group for z in group if x!=z)
    assert sum(map(len,groups))+len(left)==len(high)
    assert set.union(left,*groups)==set(high)
    return groups,left


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    groups,left=compute(12,3)
    assert not left
