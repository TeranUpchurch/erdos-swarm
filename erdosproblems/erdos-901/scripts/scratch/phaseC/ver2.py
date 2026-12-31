import re,sys
from verify_f import nonbipartite_ok,FANO
txt=open(sys.argv[1]).read(); G=[[int(v) for v in m.split(',') if v] for m in re.findall(r'\[([0-9,]+)\]',txt)]
E=[(0,1),(2,3),(4,5),(6,7)]
H=[list(L)+[a+7,b+7] for L in FANO for a,b in E]+G
H=sorted({tuple(sorted(e)) for e in H}); n=max(map(max,H))+1
print("edges",len(H),"gadget",len(G),"vertices",n,len({v for e in H for v in e}),"noncolourable",nonbipartite_ok(n,H))
