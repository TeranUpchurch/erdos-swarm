"""Verify explicit row certificates independently using integer shift operations."""
from itertools import combinations
from pathlib import Path


def verify(k):
    L=1<<k
    bound=k*L
    # All positive generators through the cutoff. The empty sum gives zero.
    gens={L}
    u=1
    while u<=bound-L:
        v=u
        while v<=bound-L:
            gens.add(L+v)
            v*=3
        u*=2
    # Every sum below bound uses at most k generators.
    sums=1
    cutoff=(1<<(bound+1))-1
    for _ in range(k):
        new=sums
        for v in gens:
            new|=sums<<v
        sums=new&cutoff
    raw=Path(__file__).with_name(f"colors{L}.md").read_text(encoding="utf8")
    groups=[list(map(int,s.split())) for s in raw.split("```")[1].strip().splitlines()]
    assert len(groups)==L//2
    assert {g[0] for g in groups}==set(range(L//2))
    all_values=[x for g in groups for x in g]
    assert len(all_values)==len(set(all_values))
    assert set(all_values)=={x for x in range(bound//2) if not sums>>(2*x+1)&1}
    pairs=0
    for g in groups:
        for a,b in combinations(g,2):
            assert (sums>>(a+b+1))&1,(a,b)
            pairs+=1
    print(L,len(groups),len(all_values),pairs)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for k in (12,13):
        verify(k)
