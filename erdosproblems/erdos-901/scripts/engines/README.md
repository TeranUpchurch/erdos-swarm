# Erdős #901: m(5), the Property B number for 5-uniform hypergraphs

Known: 32 ≤ m(5) ≤ 51 (Grill–Linzmayer 2024; Abbott–Hanson 1969). A claimed m(5) ≥ 33 has not been peer reviewed.
Goal: a 5-uniform non-2-colourable hypergraph with ≤ 50 edges.

- `hb.hpp`: bitmask hypergraphs, DPLL 2-colourability solver, brute-force verifier, Abbott–Hanson construction.
- `selftest.cpp`: Fano (m(3)=7), Abbott–Hanson 7/51/421, K_9^(5), DPLL vs brute force on 3000 random instances.
- `orbsearch.cpp`: phase B. For a permutation group G, an exact search for the fewest edges in a
  G-invariant non-2-colourable union of orbits (set cover + lazy colouring constraints).
  It rediscovers the 51-edge Abbott–Hanson hypergraph under its symmetry group (Z5 diagonal × Z7) and proves
  that no hypergraph invariant under that group has ≤ 50 edges.
- `gen_configs.py`, `transitive.g`: group families (hand-built families, and all transitive groups from GAP).
- `ihs.py`: MIP (HiGHS) variant; it stalls on groups with ~2000 orbits, so it is kept only for reference.
