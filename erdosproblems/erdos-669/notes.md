# Notes on Erdős 669 (attempt 1, 2026-12-23)

Claim: find lim F_k(n)/n^2 and lim f_k(n)/n^2. Known only for k=2 (1/2) and k=3 (1/6).
For k=4 the window is [1/48 (grid, elementary), or 1/28 per Demin (unreviewed)] to 1/14 (Melchior + pair count).

Checked by hand this session: the classical combinatorial inequalities can't close the k=4 gap.
- Pair count: sum C(r,2) t_r = C(n,2).
- Melchior: t2 >= 3 + sum_{r>=4}(r-3) t_r, so t2 >= t4. Then 7 t4 <= n^2/2, giving 1/14.
- Hirzebruch (t2 + 3/4 t3 >= n + sum_{r>=5}(r-4)t_r) and Bojanowski-Pokora (coefficient r^2/4 - r,
  which is 0 at r=4) give t4 a coefficient of 0, so they add nothing at k=4 beyond Melchior.
  Any improvement has to use geometry beyond these linear inequalities, e.g. a stability argument
  on near-simplicial dual arrangements, as prior_art suggests.
- Existence of the limit: taking disjoint unions of copies scales the line count linearly, not
  quadratically. A quadratic blow-up would need a product or projective-lift construction
  that keeps lines with exactly k points; none was found.
Outcome: none. No new result. Don't retry linear combinations of the known point-line inequalities at k=4.
