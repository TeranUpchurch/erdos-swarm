# Notes on Erdős #589 (attempt 1, 2026-12-23, short: small budget)

Known: sqrt(n log n) << g(n) <= n^{5/6+o(1)}. No new result obtained.

## Attack A: Balogh-Solymosi with [m]^d instead of [m]^3 (heuristic only)
Counts in [m]^d (lines by primitive direction v, k = m/|v| points per line, m^d/k lines):
- collinear triples T ~ sum_v m^d k^2 ~ m^{d+2} sum_{|v|<=m} |v|^{-2} ~ m^{2d} for d>=3 (m^4 log m for d=2).
- collinear 4-tuples Q ~ m^{d+3} sum |v|^{-3} ~ m^{2d} for d>3, m^6 log m for d=3.
- Random sample with prob p, delete 4-on-a-line: need p^3 <~ N/Q, so p ~ m^{-1} (d=3), p ~ m^{-d/3} (d>=4);
  sample size m^{2d/3}.
- Trivial cap: a 3-free set in [m]^d has <= 2 m^{d-1} points; p*2m^{d-1} = m^{2d/3-1} = sample^{1-3/(2d)}.
  For d=4 that is sample^{5/8} < 5/6, BUT the bound is only as good as the container count:
  one needs log(#containers of size ~m^{d-1}) <= m^{2d/3-1}. Naive container fingerprint (codegree <= m,
  average degree ~m^d) gives tau*N ~ m^{(d+1)/2}, which is far larger (m^{5/2} vs m^{5/3} at d=4).
- So the whole question for this route is a supersaturation/container lemma in [m]^d. For d=3 BS's
  answer m^{5/3} = sample^{5/6} must come from a graded container argument; replicate it for general d
  and solve the exponent LP. NOT DONE (did not have BS full text; budget).
- Warning: for d>=4, Q ~ T, i.e. 4-rich lines are as common as 3-rich ones, so the sample loses a constant
  fraction of triples too; check this does not kill supersaturation.

## Attack B (lower bound) - not pursued beyond observing
Linear 3-graph independence gives only sqrt(n log n) (Steiner systems); cubic-curve sets have linear 3-free
subsets (group law, a+b+c=0 avoided by a residue class mod 3). Need an inverse theorem for n^{2-o(1)}
3-rich lines: open (Green-Tao only for ~n^2/6).

## Best next idea
Get the Balogh-Solymosi argument in detail and run its exponent LP for [m]^d, d=4,5, and for anisotropic
boxes [m1]x[m2]x[m3]. A negative result (nothing beats 5/6) is cheap and worth recording.
