from fractions import Fraction as F
W = {3: ("01:1/2 02:1/2 12:1/2", F(3, 2)), 4: ("01:1/3 02:1/3 03:1/3 123:2/3", F(5, 3)),
     5: ("12:1/5 14:1/5 013:3/5 024:2/5 234:2/5", F(9, 5)), 6: ("024:1/2 134:1/2 015:1/2 235:1/2", F(2)),
     7: ("013:1/3 234:1/3 025:1/3 145:1/3 126:1/3 046:1/3 356:1/3", F(7, 3)),
     8: ("014:3/10 025:3/10 345:1/5 1236:2/5 456:1/5 247:3/10 157:3/10 0367:2/5", F(12, 5)),
     9: ("1234:1/2 035:1/4 256:1/4 0467:1/2 028:1/4 368:1/4 1578:1/2", F(5, 2))}
for r, (s, v) in W.items():
    w = {frozenset(t.split(":")[0]): F(t.split(":")[1]) for t in s.split()}
    inter = all(a & b for a in w for b in w)
    deg = [sum(x for h, x in w.items() if str(i) in h) for i in range(r)]
    print(r, "intersecting", inter, "maxdeg", max(deg), "total", sum(w.values()), "ok", inter and max(deg) <= 1 and sum(w.values()) == v)
