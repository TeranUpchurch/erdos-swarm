# Problem 901: partial results

\(m(n)\) is the fewest edges of an \(n\)-uniform hypergraph that is not 2-colourable. The problem asks to estimate it. The work here concerns \(m(5)\).

## Upper bound, formalized (known result)

[lean/Erdos901_m5_le_51.lean](lean/Erdos901_m5_le_51.lean) proves \(m(5)\le51\) from the Abbott–Hanson hypergraph on 17 vertices (no `sorry` or `native_decide`; recorded as kernel-verified). This is Abbott and Hanson's 1969 bound, not a new one.

## Computational results (unreviewed)

- **Symmetry:** an exact orbit search rediscovers the 51-edge hypergraph under \(\mathbb Z_5\times\mathbb Z_7\) symmetry and finds no invariant obstruction with at most 50 edges under that group.
- **Template optimality:** in the template "seven-line core crossed with five pairs plus a gadget on the pair vertices", the gadget needs at least 16 edges and the template is optimal at 51. Replacing the common core by independent random Fano planes gave no obstruction in 200 trials.
- **Core-extension LPs** ([scripts/scratch/phaseC](scripts/scratch/phaseC/)): for a seven-edge core with \(k=5,6,7\) pairs, the general run's LP bounds exclude a total of 50 or fewer edges (minimum totals 51, 58, 65). For \(k=2,3,4\) the LP bounds do not exclude it. For the triangle-core families tried, the recorded LP bounds are all well above 50.
- The import summary records that no 50-edge repair of Abbott–Hanson by small local moves was found.

No hypergraph with at most 50 edges was found.
