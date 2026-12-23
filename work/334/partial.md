# Erdős 334 — partial result: a sharp-constant counting lower bound for almost all n

## Statement proved

**Theorem.** Let 0 < c < 1/(4e²) ≈ 0.03383. The set of positive integers n that can be written as n = a + b with a, b ≥ 1 and P⁺(a), P⁺(b) ≤ c(log n)² has natural density 0.

So for almost all n, every representation n = a + b has max(P⁺(a), P⁺(b)) > c(log n)². In particular any admissible f in Problem 334 satisfies f(n) ≥ (1/(4e²) − ε)(log n)² for almost all n, and therefore for all n in a set of density 1.

Comparison with prior art: `prior_art.md` records only f(n) ≥ (log n)^{2−o(1)} for infinitely many n. This theorem removes the o(1) in the exponent, gives an explicit constant, and holds for almost all n rather than for infinitely many n. The method is elementary (Rankin's trick together with the prime number theorem). The result may be folklore, but I found no record of it in the prior art.

**Remark (sharpness of the counting method; not proved here).** The Hildebrand–Tenenbaum saddle-point asymptotic shows the Rankin estimate below is sharp to order (log x)/log log x. Then for c > 1/(4e²) we get Ψ(x, c(log x)²)² ≥ x^{1+δ/log log x}, so pure counting cannot go past the constant 1/(4e²). The random model therefore predicts f(n) = (1/(4e²) + o(1))(log n)² for almost all n. This sharpens the heuristic "(log n)^{2+o(1)}".

## Proof

Notation: x is large, L = log x, ℓ = log log x, Ψ(X, y) = #{m ≤ X : P⁺(m) ≤ y}.

**Step 0 (reduction).** Fix c < c' < 1/(4e²) and set Y = c'L². For n ∈ (x, 2x] we have c(log n)² ≤ c(L + log 2)² ≤ Y once x is large. If n ∈ (x, 2x] is representable, then n = a + b with 1 ≤ a, b < 2x and both a and b Y-smooth. So the number of representable n ∈ (x, 2x] is at most Ψ(2x, Y)². We will show Ψ(2x, Y) ≤ x^{1/2} exp(−δL/ℓ) for some δ = δ(c') > 0. Then the count is at most x·exp(−2δL/ℓ) = o(x). Summing over the dyadic ranges (x_j, 2x_j] with x_j = X/2^j shows that at most o(X) integers n ≤ X are representable. This uses the bound for the ranges with x_j ≥ √X and the trivial bound for the rest, which contribute at most 2√X.

**Step 1 (Rankin).** For every σ > 0,
Ψ(X, y) ≤ Σ_{m: P⁺(m)≤y} (X/m)^σ = X^σ ∏_{p≤y} (1 − p^{−σ})^{−1}.
Hence
log Ψ(X, y) ≤ σ log X + Σ_{p≤y} p^{−σ} + Σ_{p≤y} Σ_{k≥2} p^{−kσ}/k.

**Step 2 (choice of σ).** Let F_η(s) = s + (1+η)√c' e^{−2s}. Its minimum over s ∈ ℝ is (1/2)(1 + log(2(1+η)√c')). Since 2√c' < 1/e, we can fix η > 0 so small that 2(1+η)√c' < 1/e. Then we fix s with F_η(s) = −2δ < 0. Take σ = 1/2 + s/ℓ. As x → ∞, σ → 1/2, so 0.4 ≤ σ ≤ 0.6 for large x.

**Step 3 (the k ≥ 2 terms).** For p ≤ Y and σ ≥ 0.4 we have Σ_{k≥2} p^{−kσ}/k ≤ p^{−2σ}/(1 − 2^{−0.4}) ≪ p^{−1} p^{2|s|/ℓ} ≤ p^{−1} Y^{2|s|/ℓ}. Also Y^{2|s|/ℓ} = exp(2|s|(2ℓ + log c')/ℓ) = O(1). So this sum is O(Σ_{p≤Y} 1/p) = O(log log Y) = O(log ℓ) = o(L/ℓ).

**Step 4 (the main prime sum).** By the prime number theorem, π(t) ≤ (1+η) t/log t for all t ≥ t₀(η). Partial summation gives
Σ_{p≤Y} p^{−σ} = π(Y)Y^{−σ} + σ ∫_2^Y π(t) t^{−σ−1} dt
≤ O_η(1) + (1+η)[ Y^{1−σ}/log Y + σ ∫_2^Y t^{−σ}/log t dt ].
Split the integral J = ∫_2^Y t^{−σ}/log t dt at √Y. The piece on [2, √Y] is at most Y^{(1−σ)/2}/((1−σ) log 2) = O(Y^{(1−σ)/2}). On [√Y, Y], integrate by parts:
I := ∫_{√Y}^Y t^{−σ}/log t dt ≤ Y^{1−σ}/((1−σ) log Y) + (1/(1−σ)) ∫_{√Y}^Y t^{−σ}/log² t dt ≤ Y^{1−σ}/((1−σ) log Y) + (2/((1−σ) log Y)) I.
Since 1 − σ ≥ 0.4, this gives I ≤ (1 + O(1/log Y)) Y^{1−σ}/((1−σ) log Y). Therefore
Σ_{p≤Y} p^{−σ} ≤ (1+η)(1+o(1)) · (Y^{1−σ}/log Y)(1 + σ/(1−σ)) + O(Y^{(1−σ)/2})
= (1+η)(1+o(1)) Y^{1−σ}/((1−σ) log Y) + O(Y^{(1−σ)/2}).
Now evaluate the pieces. log Y = 2ℓ + log c'. Hence
Y^{1−σ} = Y^{1/2} Y^{−s/ℓ} = √c' L · exp(−s(2ℓ + log c')/ℓ) = √c' e^{−2s} L (1 + o(1)),
and (1−σ) log Y = (1/2 − s/ℓ)(2ℓ + log c') = ℓ(1 + o(1)). The error term satisfies Y^{(1−σ)/2} = O(√L) = o(L/ℓ). So
Σ_{p≤Y} p^{−σ} ≤ (1+η)√c' e^{−2s} (L/ℓ)(1 + o(1)) + o(L/ℓ).

**Step 5 (conclusion).** With X = 2x, σ log X = L/2 + sL/ℓ + O(1). Combining Steps 1, 3 and 4:
log Ψ(2x, Y) ≤ L/2 + (L/ℓ)(s + (1+η)√c' e^{−2s}) + o(L/ℓ) = L/2 − 2δ L/ℓ + o(L/ℓ) ≤ L/2 − δ L/ℓ
for x large. This is the bound Step 0 needs. ∎

## Sanity check of the constant
Take c' = 0.9/(4e²). At the optimal s = (1/2) log(2√c') = −0.5 + (1/4) log 0.9 ≈ −0.526 (with η = 0), F_0(s) = s + 1/2 ≈ −0.026 < 0. At c' = 1/(4e²) the minimum is exactly 0, which is why the threshold is 1/(4e²).

## What remains
- The real problem: an upper bound on f. Even (log n)^{O(1)}, or exp((log n)^c) with c < 1, is open, conditionally or not. The best claimed bound is n^{o(1)} (Howe et al., unrefereed, assuming a 7/8 zero-free region).
- Any lower bound that beats the counting constant 1/(4e²) for almost all n, or that beats (log n)² for infinitely many n. That would need a structural obstruction stronger than counting. The quadratic-character obstruction only gives n₂(p), which is ≪ (log p)² under GRH.
- The matching heuristic upper bound f(n) ≤ (1/(4e²) + ε)(log n)² for almost all n is unproved.
