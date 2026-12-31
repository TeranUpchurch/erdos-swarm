"""Exhaust the forced deck layers, including all partial sums and nonmaximal inputs."""
from collections import Counter
from check_projection import smooth


def test(k,S,m,stats):
    N,D=2**k,2**(k-1)
    assert {0,1,D}<=S
    ball=[{0}]
    for _ in range(m+1):
        ball.append({(a+s)%N for a in ball[-1] for s in S})
    R=lambda x:(-x-1)%N
    for mask in range(1,1<<N):
        A={x for x in range(N) if mask>>x&1}
        if any((x+y+1)%N in ball[m] for x in A for y in A):
            continue
        B={x for x in A if (x+D)%N not in A}
        dist={z:i for i in reversed(range(m+2)) for x in A for s in ball[i] for z in [(x-s)%N]}
        Z=[set() for i in range(m+1)]
        labels=Counter()
        for x in B:
            for y in B:
                w=(x+y+1+D)%N
                if w not in ball[m]:
                    continue
                labels[w]+=1
                stats["edges"]+=1
                assert w not in ball[m-1] and (w+D)%N not in ball[m]
                for i in range(m+1):
                    for p in ball[i]:
                        if (w-p)%N not in ball[m-i]:
                            continue
                        z=(x-p)%N
                        z1=(z+D)%N
                        assert (dist[z],dist[z1],dist[R(z)],dist[R(z1)])==(i,i+1,m-i+1,m-i)
                        Z[i].add(z)
                        stats["positions"]+=1
                        if i and i<m:
                            stats["interior"]+=1
        assert len(set.union(*Z,{(z+D)%N for group in Z for z in group}))==2*sum(map(len,Z))
        assert all({R(z+D) for z in Z[i]}==Z[m-i] for i in range(m+1))
        assert N-2*len(A)>=2*len(Z[0])+2*sum(map(len,Z[1:m]))
        assert all(len(Z[i])>=max(labels.values(),default=0) for i in range(m+1))
        stats["sets"]+=1


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    stats=Counter()
    for k in range(3,5):
        for S in [smooth(k,k),{0,1,2**(k-1)},{0,1,3,2**(k-1)}]:
            for m in range(1,5):
                test(k,S,m,stats)
    print(dict(stats))
