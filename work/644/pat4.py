# check a hand pattern for adv4 instance
from cov import lp
from adv4 import E12, masses, TYPE
def check(mm, fam, s=5):
    # verify pattern validity: masks of bad-pair atoms intersect
    for u, v in E12:
        if mm[u] > 1e-12 and mm[v] > 1e-12:
            for S in fam[u]:
                for T in fam[v]:
                    assert S & T, (u, v, S, T)
    bits = [sum(1 << S for S in f) for f in fam]
    act = [a for a in range(12) if mm[a] > 1e-12]
    v, sup, d, sol = lp([mm[a] for a in act], [bits[a] for a in act], s)
    return v, [(act[a], S, round(x, 4)) for a, S, x in sol]
if __name__ == '__main__':
    p = (0.01, 0.01, 0.52); m = masses(p)
    g = [0, 0, 0, 0, 0.1467, 0.8533]
    mm = [m[a]-g[a] for a in range(6)] + g
    ALL = list(range(1, 32))
    fam = [[] for _ in range(12)]
    fam[0] = [31]; fam[1] = [31]; fam[2] = [3, 28]
    fam[3] = ALL; fam[4] = ALL; fam[5] = ALL
    fam[6] = [31]; fam[7] = [31]; fam[8] = [3, 28]
    fam[9] = [1, 2, 4, 8, 16]; fam[10] = [1, 2, 4, 8, 16]
    fam[11] = [(1 << i) | (1 << j) for i in (0, 1) for j in (2, 3, 4)]
    # unrestricted atoms with no bad pair: drop them (mass irrelevant)
    from adv4 import E12 as E
    used = {x for e in E for x in e if mm[e[0]] > 1e-12 and mm[e[1]] > 1e-12}
    mm2 = [mm[a] if a in used else 0 for a in range(12)]
    print(check(mm2, fam))
