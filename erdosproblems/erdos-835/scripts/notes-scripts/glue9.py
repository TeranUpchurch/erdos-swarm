"""v=10 two-point gluing: for a perfect matching F_c of W (8 pts), list STS(9) on W+{inf} containing {inf}+e, e in F_c.
Check whether two such completions can be triple-disjoint."""
import itertools
W=list(range(8)); INF=8
def sts9_all():
    # enumerate all STS(9) on 9 points via backtracking over pairs
    pts=list(range(9)); res=[]
    pairs=list(itertools.combinations(pts,2))
    def rec(cov,tr):
        free=[p for p in pairs if p not in cov]
        if not free: res.append(frozenset(tr)); return
        a,b=free[0]
        for c in pts:
            if c in (a,b): continue
            t=tuple(sorted((a,b,c)))
            ps=list(itertools.combinations(t,2))
            if any(p in cov for p in ps): continue
            rec(cov|set(ps),tr+[t])
    rec(set(),[]); return res
A=sts9_all(); print('labelled STS(9):',len(A))
F=[(0,1),(2,3),(4,5),(6,7)]
comp=[S for S in A if all(tuple(sorted(e+(INF,))) in S for e in F)]
print('completions of fixed matching:',len(comp))
inner=[frozenset(t for t in S if INF not in t) for S in comp]
dis=[(i,j) for i,j in itertools.combinations(range(len(inner)),2) if not (inner[i]&inner[j])]
print('triple-disjoint pairs of completions:',len(dis))
