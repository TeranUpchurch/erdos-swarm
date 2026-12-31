#!/usr/bin/env python3
"""Hand-built group families for the orbit-union search (phase B, wave 1).
Usage: gen_configs.py <n> <E> <vmax>  -> config lines on stdout."""
import sys

n, E, vmax = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
vmin = 2 * n - 1
primes = [p for p in range(3, 64) if all(p % q for q in range(2, p))]
out = []

def add(spec, v):
    if vmin <= v <= vmax:
        out.append(f"{n} {E} {spec}")

for v in range(vmin, vmax + 1):
    add(f"cyc:{v}", v)
    add(f"dih:{v}", v)
for p in primes:
    for d in range(2, p):
        if (p - 1) % d == 0:
            add(f"aff:{p}:{d}", p)
    add(f"psl:{p}", p + 1)
for a in range(2, 26):
    for b in range(a, 26):
        add(f"prod:{a}:{b}", a * b)
# intransitive: Z_k diagonal on t cycles, plus a "core" block
cores = [("", 0)] + [(f"fix:{f}", f) for f in range(1, 9)] + \
        [(f"cyc:{m}", m) for m in range(3, 14)] + [(f"dih:{m}", m) for m in range(4, 12)] + \
        [("aff:7:3", 7), ("aff:11:5", 11), ("aff:13:3", 13), ("aff:13:4", 13), ("psl:7", 8), ("psl:5", 6)]
for k in range(3, 13):
    for t in range(1, 7):
        for cs, cv in cores:
            if t == 1 and cs == "":
                continue
            spec = f"semi:{k}:{t}" + (f"+{cs}" if cs else "")
            add(spec, k * t + cv)
# two cyclic/dihedral blocks with independent rotations
for a in range(3, 26):
    for b in range(a, 26):
        add(f"cyc:{a}+cyc:{b}", a + b)
        add(f"dih:{a}+dih:{b}", a + b)

seen = set()
for line in out:
    if line not in seen:
        seen.add(line)
        print(line)
