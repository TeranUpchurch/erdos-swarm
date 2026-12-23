# Notes, problem 644

## Key finding (attempt 1)
nu_r := max fractional matching number of an INTERSECTING family of nonempty subsets of [r].
- LOWER BOUND (proved, easy): all k-subsets of an n-set, with n/(n-k) > nu_r, have (r,2); tau = n-k+1.
  Proof: M(x) = {i : x not in E_i}. No 2-transversal iff {M(x)} pairwise intersecting (and nonempty);
  uniform weight 1/(n-k) on the M(x) is a fractional matching of total n/(n-k).
  So liminf f(k,r)/k >= 1/(nu_r - 1) for every r.
- Computed (nu.py, SCIP): nu_3=3/2, nu_4=5/3, nu_5=9/5, nu_6=2, nu_7=7/3, nu_8=12/5.
  1/(nu-1) = 2, 3/2, 5/4, 1 (exactly the 1992 theorem), 3/4 (conjecture for r=7), 5/7 for r=8.
- CONJECTURE: c_r = 1/(nu_r - 1) for all r>=3. This would answer both questions at once.
- r = q^2+q+1 (projective plane): nu_r >= r/(q+1).

## Structural lemma (proved)
tau(F) > ck implies tau*(F) >= 1+c; the optimal fractional cover g gives F inside {E : g(E)>=1}.

## Dead / stuck
- Existence of c_r by blow-up: layered product kills either tau or the edge size; adversary's layering depends on S.
- Existence by N-move games: for a fixed number of moves the limit exists, but interchange N->inf, k->inf fails
  (atoms smaller than 2^N/k).
