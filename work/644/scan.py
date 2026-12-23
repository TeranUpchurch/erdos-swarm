import sys, time
from prof import *
sets = {"a": [[(x, round(1 - x, 4), 0)] for x in (.66, .68, .72, .74, .76, .8)],
        "b": [[(x, round(1 - x, 4), 0, 0)] for x in (.65, .7, .75, .8)] + [[(.5, .3, .2, 0)], [(.6, .2, .2, 0)]]}
t0 = time.time()
for g in sets[sys.argv[1]]:
    if time.time() - t0 > 55: print("stopped before", g); break
    P = orbit(g); x = nstar(P, tl=20)
    if x is None: print(g, "no sol"); continue
    print(g, "n<=%.4f (bd %.4f)" % x[:2], "c<=%.4f" % cost(P, x[0]), [P[j] for j in x[3]], flush=True)
