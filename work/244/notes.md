# Notes on Erdős 244 (attempt 1, 2026-12-23)

Claim: for every real C>1, A_C = {p + floor(C^k)} has positive lower density.
Write a_k = floor(C^k), K = log x / log C, r(n) = #{(p,k): p+a_k = n}.

## Numerics (search.py, N = 2e6)
Proportion of n <= N that are represented, with 1-exp(-1/log C) in brackets:
3/2: 0.898 (0.915), 5/3: 0.862 (0.859), sqrt2: 0.864 (0.944), e: 0.663 (0.632),
2: 0.534 (0.764), 3: 0.357 (0.598), 1.1: 1.0, 10: 0.297 (0.352), pi: 0.611 (0.583).
Everything is stable in N. There is no sign of density 0. Integer C fall well below the
heuristic because a_k = 0 mod C. sqrt2 is low because every other a_k is a power of 2.

## Key reduction (standard, not new)
By Cauchy–Schwarz plus the Selberg upper sieve for prime pairs:
|A_C ∩ [1,x]| >> x / (log C * (1 + avg_K/log C)), where
avg_K = K^{-2} Σ_{k<l<=K} h/φ(h) and h = a_l - a_k.
Also h/φ(h) = Σ_{d|h} μ²(d)/φ(d). Primes q > log x/loglog x contribute O(1), so
avg_K << Σ_{d: P+(d) <= y} ρ_d / φ(d), with y = log x/loglog x and
ρ_d = (collision frequency of a_k mod d over pairs k<l<=K).
- The trivial bound ρ_d <= 1 gives |A_C ∩ [1,x]| >> x/loglog x for EVERY C. This is not new.
- The converse is a heuristic and the real obstruction: lower density 0 essentially needs
  a_k to be heavily concentrated mod MANY small primes at once. This holds for a
  sequence of scales, with Σ_q ρ_q/q unbounded. If a_k = 0 mod Q_K, where Q_K is the
  primorial of y_K → ∞, for all k in [εK, K], then the density really does go to 0. So any
  proof must rule this concentration out for the specific C.

## Attacks tried
1. **Counterexample: build C by nested intervals so that a_k ≡ c mod Q for all large k.**
   Given a_k, the possible a_{k+1} form a window of about C consecutive integers. So you
   can force a class mod Q only when Q is about C or smaller, which means a bounded
   modulus and bounded density loss. Rigidity backs this up. If a_k ≡ c (mod q) for all
   k >= k0, then ξ C^k with ξ = (C-1)/q lies within 2/q of an integer for every k. When
   q > 4e C(C+1)², Pisot's theorem makes C a Pisot number, and Ballot–Luca covers that
   case. DEAD for exact classes.
2. **Counterexample with a rotating adversary.** At step k, pick a set T_k of primes whose
   product is <= C and force a_k ≡ 0 mod ∏T_k. The budget is Σ_q f_q log q <= log C,
   where f_q is the frequency of q in T_k. This forces Σ f_q²/q <= loglog(log C) + O(1),
   which stays bounded, so the density stays positive. An entropy count over all paths
   (about log C bits per step, against a deficit Σ c_q log q → ∞ that would be needed)
   says no choice of C can achieve unbounded avg_K "generically". It is only a heuristic,
   because one fixed C is a single path, not a count.
3. **Proof by choosing a subset S of k with good statistics.** This needs the
   non-concentration of a_k mod q for the specific C anyway. Same obstruction.
4. **Rational C = r/s.** Here s a_{k+1} - r a_k lies in (-s, r), which is an exact
   bounded-error linear relation. The question becomes the distribution of
   floor((r/s)^k) mod q. That is Mahler-type and open: it is not even known whether
   floor((3/2)^k) is even with density 1/2. Forman–Shapiro only give infinitely many of
   each parity. What is needed (Σ_q ρ_q/q bounded) is weaker than equidistribution but
   still out of reach.
5. **Pisot-type rigidity on finite runs.** A long run of k with a_k ≡ c (mod q), q >> C³,
   should force C to be algebraic and of Pisot/Salem type (Kronecker–Pisot Hankel
   determinant argument, made finite). At best this gives ρ_q <= 1-δ for q > q0(C).
   But Σ (1-δ)/q still diverges, and ρ_q = 1/2 (two alternating classes) needs no long
   runs. This does not improve on x/loglog x. DEAD as a route to density.
6. **Large C.** The bound becomes x/log C·(1 + avg/log C)^{-1}, so you would need
   avg_K << log C. But avg_K can only be bounded by about loglog x. DEAD.
7. **Subsequences.** If C^m is an integer, Pisot or Salem for some m, then the k = mj
   subsequence plus Romanoff or Ballot–Luca gives the result. This is trivial and not new.

## Assessment
Any proof for all C has to show that floor(C^k) is not concentrated mod many small
primes at once, for every non-Pisot C, including C = 3/2. That is Mahler/
Vijayaraghavan territory. A counterexample has to beat the entropy count in attack 2,
which looks impossible. The answer is almost certainly "yes", but it is out of reach
with known tools.

## Best next ideas
- Make attack 5 rigorous as a lemma: for non-Pisot C and q > q0(C), the maximum class
  frequency of a_k mod q is <= 1-δ(C). It would need to be combined with a way to bound
  Σ ρ_q/q using correlations ACROSS primes. For example, if a_k is concentrated mod q1
  and mod q2, then by CRT it is concentrated mod q1·q2, and rigidity applies to large
  products. This is the most promising untried direction. With m primes concentrated at
  level 1-δ each, the joint class mod ∏q has frequency >= 1-mδ, and that needs to be
  turned into long runs.
- Prove the result for upper density only, by finding good scales.

## Attack 8 (CRT + rigidity, pushed further)
Suppose avg_K is large. Then ρ_d >= ε for some large squarefree d, so some class mod d
has frequency >= ε among k <= K. That set E of k has density ε but need not contain long
runs.
- If E contains an AP with bounded difference m <= 1/ε, rigidity for C^m applies once
  d > C^{3m}, so C^m is Pisot.
- In general, Szemerédi only gives APs with difference up to about K/L, and rigidity
  needs d > C^{3m}, which fails.
For a general E, the condition says that ||ξ C^n|| < 1/d on a set of n of positive
density, with ξ = C^{k0}/d varying. Excluding this for non-Pisot C is exactly the open
"positive-density Pisot" problem: it is unknown even for C = 3/2. DEAD with current tools.
