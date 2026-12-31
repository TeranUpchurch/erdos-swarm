# Notes on 901

## December 28, 2026

- Compiled explicit constructions to seed the search ([constructions.md](scripts/scratch/constructions.md)).
- Reported by others and not to be repeated (Iordanis preprint, unreviewed): \(m_{11}(5)=m_{12}(5)=66\); no obstruction with at most 50 edges contains 44 or more Abbott–Hanson edges; no invariant obstruction for 1470 cycle types with \(13\le v\le25\).
- Search engines: orbit, radius (remove and re-add edges), weighted local search, exact-table local search ([scripts/engines](scripts/engines/)). The MIP variant stalls near 2000 orbits.

## December 23, 2026

- Prior-art check: no resolution of the estimate found.

## Suggested next steps

1. Invariance under small-order elements or non-cyclic groups, \(v=13\) to 22.
2. Local search from non-Abbott–Hanson starts, such as the 66-edge \(S(4,5,11)\).
3. Mixed-size cores with gadgets applied non-uniformly.
4. Asymmetric versions of the construction differing in at least 8 edges.
