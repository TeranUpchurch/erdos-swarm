"""First-hit rounding and reflected exclusions. Desktop Codex 2027-01-02."""
from fractions import Fraction
from random import Random


def test(n):
    G=range(n)
    M=(2,4)
    outer=(1,2,4,8)
    D=[{x for x in G if any((z+m*x)%n<=4 for m in outer)} for z in G]
    C=[{x for x in G if any((z+m*x)%n==0 for m in M)} for z in G]
    for z in G:
        for x in C[z]:
            for y in G:
                if any((q*y-p*x)%n<=1 for p in (1,2) for q in (1,2)):
                    assert y in D[z]
    hit=[{x for x in G if x in d or -x%n in d} for d in D]
    win=[{x for x in c if -x%n not in d} for c,d in zip(C,D)]
    prob=sum(Fraction(sum(x in w for w in win),sum(x in h for h in hit)) for x in G)
    assert prob>=Fraction(sum(map(len,win)),40)
    order=list(G)
    rng=Random(1146)
    count=0
    for _ in range(32):
        rng.shuffle(order)
        B=set()
        seen=set()
        for z in order:
            B.update(win[z]-seen)
            seen.update(hit[z])
        assert len(seen)==n
        for p in (1,2):
            for q in (1,2):
                for x in B:
                    for y in B:
                        assert (-p*x-q*y)%n not in (0,1)
                        count+=1
    print(n,prob,count)


if __name__=='__main__':
    for n in (32,64,128):
        test(n)
