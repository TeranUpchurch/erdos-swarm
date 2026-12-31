import random, sys
from e195_beam import legal
def attempt(B, rnd, steps):
    pos, seq = {}, []
    for _ in range(steps):
        cand = [v for v in range(0, B+1) if v not in pos and legal(v, pos, seq)]
        if not cand: break
        cand.sort(key=lambda v: v + rnd.random()*3)
        y = cand[0] if rnd.random() < 0.7 else rnd.choice(cand[:5])
        pos[y] = len(seq); seq.append(y)
    m = 0
    while m in pos: m += 1
    return m, seq
B = int(sys.argv[1]); rnd = random.Random(2)
best = max((attempt(B, rnd, B+1) for _ in range(40)), key=lambda r: r[0])
print(f"N-case B={B}: covers [0,{best[0]}) ; prefix {best[1][:40]}")
