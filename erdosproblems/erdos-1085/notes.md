# Notes on Erdős 1085 (unit distances in R^d)

## Status of the question
- d >= 4 is settled (Brass, van Wamelen, Erdős–Pach, Swanepoel). The open part is d = 2 and d = 3, which is the classical unit distance problem. A `full` answer would need the order of growth in the plane (exponent somewhere in [~1.048, 4/3 - delta]) and in R^3 (exponent in [4/3, 295/197]). That is far out of reach in one session.

## Attacks considered (session of 2026-12-23, small budget)
1. **Lift the planar n^{1+c} sets to R^3 by a product A x B, with B an arithmetic progression.** A pair is at unit distance iff |a-a'|^2 = 1 - (b-b')^2. Counting shows this works only if A has very many pairs at each of the N special distances sqrt(1 - j^2 t^2). If arbitrary distances were allowed, the count would give an exponent above 3/2, which contradicts the known upper bound. So the distance set is the real constraint. In Z^2 x Z this is exactly r_3(m), giving Erdős's n^{4/3} log log n. Conclusion: no black-box lift. One needs genuinely ternary arithmetic.
2. **Number-field ternary analogue.** This is the most promising route to a NEW R^3 lower bound n^{4/3+c}. Take a totally real F of large degree k with bounded root discriminant (a class field tower), the ternary form x x-bar + y^2 or x^2+y^2+z^2 over O_F, one real place free (R^3), and the other places bounded. By Siegel's mass formula, r_Q(alpha) is about N(alpha)^{1/2} times an L(1, chi) factor for a quadratic extension of F. That factor can be exponentially large in k when the small primes split. This is the same kind of gain as in the planar class-field-tower disproof (arXiv 2605.20695). Not carried out: it needs local densities, the genus vs. class issue for ternary forms (spinor exceptions), and box counting uniform in k. That is a research paper, not a session. **This is the best next idea**, together with reading 2605.20695 in order to copy its counting framework.
3. **Sphere of radius 1/sqrt2 (orthogonality graph).** This gives only Theta(n^{4/3}) (Erdős–Hickerson–Pach upper bound on the sphere). Dead for beating 4/3.
4. **Lenz-type circle + axis in R^3.** Only O(n) pairs, because one can only place 2 axis points. Dead.
5. **Upper bounds (plane / R^3).** These are 40-year-old barriers. The 2026 power saving is astronomically small, and the R^3 polynomial partitioning stalls at Zahl's bound. No new idea was found here. Not attempted in depth.

## Result
none. Nothing new was proved.
