import re,itertools
from verify_f import nonbipartite_ok
FANO=[(0,1,3),(1,2,4),(2,3,5),(3,4,6),(0,4,5),(1,5,6),(0,2,6)]
for f,E in (('lsn_k3_K30_s31.out',[(0,1),(2,3),(4,5)]),('lsn_k2_K37_s32.out',[(0,1),(2,3)]),('ls_w12_K23b.out',[(0,1),(2,3),(4,5),(6,7)])):
    G=[tuple(int(v) for v in m.split(',') if v) for m in re.findall(r'\[([0-9,]+)\]',open(f).read())]
    H=sorted({tuple(sorted(e)) for e in [list(L)+[a+7,b+7] for L in FANO for a,b in E]+[list(g) for g in G]})
    ports=[(a,b) for a,b in itertools.combinations(range(7,max(map(max,H))+1),2) if all(tuple(sorted(L+(a,b))) in H for L in FANO)]
    print(f,len(H),"verts",len({v for e in H for v in e}),"noncol",nonbipartite_ok(max(map(max,H))+1,H)[0],"ports",ports)
