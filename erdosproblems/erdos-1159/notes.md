# Notes on Erdős #1159 (attempt 1, 2026-12-23, short budget)

Outcome: **none**. Nothing new was proved.

## Attacks tried and where each stopped
1. **Local search (search.py, simulated annealing with point flips)** on PG(2,p), p prime.
   - Cap 5: found for p=13 (|S|=35). Not found for p=17..37.
   - Cap 6: found for p=17 and p=23. Not found for p=31, 41, 53.
   - This search is weak, and other groups using Singer-orbit SAT did better. Treat the results as no evidence either way. Do not repeat a plain annealing search.
2. **Moment method for a lower bound (cap 4).** Let t_i be the number of lines meeting S in i points. Σ i t_i = n(q+1) and Σ i(i-1) t_i = n(n-1). The inequality Σ(i-1)(i-4)t_i ≤ 0 gives n² - (4q+5)n + 4(q²+q+1) ≤ 0, so n ∈ 2q+5/2 ± sqrt(6q+9/4). This does not contradict the Blokhuis bound n ≥ 3(p+1)/2. In general, a mean μ and the forced variance ≈ μ give C ≥ μ²/(μ-1) ≥ 4 and nothing more. Going further needs control of collinear triples (the third moment), and I have none. Dead with second moments only.
3. **Unions of function graphs {(x,f_i(x))}.** Blocking reduces to this: for every slope a, the multisets {f_i(x) - a x} together cover F_p with bounded multiplicity. One graph is impossible by the Rédei directions theorem (a nonlinear f determines at least (p+3)/2 directions). Random f_i need m ~ log p graphs (coupon collector). I found no structured family that beats this.
4. **Singer-cycle / Fourier reformulation.** S ⊂ Z_n with n = q²+q+1, and the lines are translates of a perfect difference set D with |D̂(χ)| = sqrt(q) for every χ ≠ 1. The variance of the line counts is then exactly q(|S| - |S|²/n)/n ≈ mean. So the line counts always have Poisson-like second moments, and Fourier analysis alone recovers only C ≥ 4. Making the counts bounded needs higher-order cancellation (third and higher correlations of S against D). Coset-union constructions for a divisor m of n give counts of about q/m, which is unbounded unless m ~ q.
5. **Curves of growing degree (lacunary trinomials y = x^k).** A line meets the curve in the roots of x^k - ax - b. Lacunary root bounds are about sqrt(p), not O(1). Surjectivity for every a fails for the same reason as in attack 3. Asgarli–Ghioca–Yip rules out bounded unions of curves of fixed degree.

## Best next ideas (not tried)
- A third-moment inequality for cap 4 in PG(2,p), using Rédei polynomials or a lacunary polynomial to bound the number of 4-secants through a point. This might prove c(PG(2,p)) ≥ 5 for all large p, which would be a genuine partial result.
- Exact or SAT search for cap-5 sets in PG(2,p) for p ≤ 50 that are invariant under a subgroup of order (p-1) or 3 of the Singer group. The aim is to find a pattern.
