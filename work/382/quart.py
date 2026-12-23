# quartics with integer roots, sum in {0,1,2,3}; group by (e2,e3) and sum; look for 3-term APs of e4
# containing a member with a repeated root.
import sys
from collections import defaultdict
R = int(sys.argv[1])
G = defaultdict(dict)
for s in range(4):
    for r1 in range(-R, R+1):
        for r2 in range(r1, R+1):
            for r3 in range(r2, R+1):
                r4 = s - r1 - r2 - r3
                if r4 < r3: break
                if r4 > R: continue
                e2 = r1*r2 + r1*r3 + r1*r4 + r2*r3 + r2*r4 + r3*r4
                e3 = r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4
                e4 = r1*r2*r3*r4
                rep = (r1 == r2 or r2 == r3 or r3 == r4)
                d = G[(s, e2, e3)]
                d[e4] = d.get(e4, False) or rep
cnt = 0
for key, d in G.items():
    if len(d) < 3: continue
    cnt += 1
    cs = sorted(d); S = set(cs)
    for i in range(len(cs)):
        for j in range(i+1, len(cs)):
            m = cs[j] - cs[i]
            if cs[j] + m in S:
                trip = (cs[i], cs[j], cs[j]+m)
                if any(d[x] for x in trip) or len(sys.argv) > 2:
                    print('AP', key, trip, [d[x] for x in trip])
print('groups>=3:', cnt)
