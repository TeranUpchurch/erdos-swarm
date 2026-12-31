# <separate-compute-repo>

Generators for hard CNF graph-colouring benchmarks, solved with CaDiCaL and Kissat on GitHub Actions.

- `scripts/genloc.py k m out.cnf`: local Latin-square abstraction (bench-a).
- `scripts/genball.py k r out.cnf`: radius-r neighbourhood colouring (bench-b).
- Workflows `bench-a` / `bench-b` (workflow_dispatch, input `ks`).
