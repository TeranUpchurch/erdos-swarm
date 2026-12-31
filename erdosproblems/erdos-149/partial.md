# Problem 149: partial results

The problem is the strong chromatic index bound \(\chi'_s(G)\le \tfrac54\Delta^2\). No results are established here; only exploratory computation exists and no search output is recorded (the one saved result file is empty).

- [sq.c](scripts/sq.c): random local search over graphs of maximum degree \(D\), computing the strong chromatic index exactly by branch and bound, looking for a value above \(\lfloor 5D^2/4\rfloor\).
- [sq2.c](scripts/sq2.c): the same goal with simulated annealing seeded from blow-ups of \(C_5\).
- [sc.c](scripts/sc.c): searches for a strong clique (pairwise conflicting edges) larger than \(\lfloor 5D^2/4\rfloor\), which would disprove the bound.
- [scsat.py](scripts/scsat.py): exact SAT test for a strong clique of a given size on \(n\) vertices with maximum degree at most \(D\).
