# Problem 64: partial results

The problem asks whether every graph with minimum degree 3 has a cycle of length \(2^k\) for some \(k\ge 2\). No solution is claimed here.

## Staged Lean leaf: at most ten vertices

[oma-staged/proofs](oma-staged/proofs/) holds one Lean 4 leaf (no `sorry`) for a sub-goal of a reduction tree. Its argument, as described in the file:

- Take a graph on at most ten vertices with a vertex \(v\) of degree at least four and no 4-cycle, with the further degree hypotheses of the sub-goal.
- Each neighbour of \(v\) has at most one neighbour inside \(N(v)\) and its own private neighbours outside \(N[v]\). Counting these against the at most \(9-\deg v\) outside vertices forces two triangles \(vaa'\) and \(vbb'\) with outside neighbours, and at most one further outside vertex \(z\).
- Degree three at the outside neighbours forces \(z\) to see both sides, which gives an 8-cycle.

Status: proof draft in Lean. The CI workflow to check it is included, but no verdict is recorded in this folder. It depends on a reduction module that is not stored here.

## Computation

Status: programs only; no output is recorded.

- [search/search.c](search/search.c) looks for a cubic counterexample among \(\mathbb Z_m\) voltage lifts of small cubic base multigraphs, filtering for absence of \(C_4\), \(C_8\), \(C_{16}\) and testing longer power-of-two lengths under a node budget. It includes a self-test against a naive cycle finder.
- [search/small.c](search/small.c) enumerates graphs on at most 10 vertices with minimum degree at least 3, some degree above 3, no \(C_4\), and further degree conditions, and reports which lack an 8-cycle.
