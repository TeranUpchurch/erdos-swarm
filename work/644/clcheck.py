# General 4-row static cover value (heuristic upper bound) for given closing configs. usage: python clcheck.py tl
import sys
from cov import static
ATOMS = list(range(1, 15))
def val(V, A, tl, seed=0):
    n = 14; m = [A.get(s, 0) for s in ATOMS]+[V.get(s, 0)-A.get(s, 0) for s in ATOMS]; E = set()
    for i, s in enumerate(ATOMS):
        for j, u in enumerate(ATOMS):
            if s | u == 15: E.add(tuple(sorted((i, j)))); E.add((i, j+n))
    r = static(m, sorted(E), 4, target=0, tl=tl, seed=seed)
    return r[0], r[1]
cfgs = [({1: 0.187, 2: 0.187, 4: 0.187, 7: 0.271, 8: 0.187, 11: 0.271, 13: 0.271, 14: 0.271}, {2: 0.062, 4: 0.187, 11: 0.187, 13: 0.062}),
        ({3: 0.242, 6: 0.132, 7: 0.083, 11: 0.216, 13: 0.458, 14: 0.326}, {6: 0.121, 11: 0.129, 13: 0.121}),
        ({7: 0.444, 10: 0.111, 11: 0.333, 12: 0.222, 13: 0.222, 14: 0.111}, {7: 0.111, 10: 0.111, 13: 0.111})]
tl = float(sys.argv[1])
for V, A in cfgs:
    v, sol = val(V, A, tl)
    print(round(v, 4), [(a, bin(S)[2:], round(x, 3)) for a, S, x in sol])
