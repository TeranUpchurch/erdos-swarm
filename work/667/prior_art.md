# Prior art for Erdős Problem 667

## verdict
open

## evidence
- Every full-problem source I opened says the question is still open or shows no proof: erdosproblemaday report 667, Ivaj1/erdos-667-implies-159, Ivaj1/erdos-667-strict-steps, and Yu's Zenodo records 24766120 and 24766131.
- formal-conjectures PR 4370 formalises the main statement as 'research open'. Only monotonicity, the endpoint and the q=1 bounds are marked solved.
- lefttosolve2 PR 292456 lists reductions/Erdos667.erdos_667.R2.lean. The file is conditional (H1: p=3, H2: all p≥4, both unproved), so it is not a solution despite its place in a 'verified' batch.
- The Palomar entry is only the q=1 variant (ramsey_bounds).
- lean4human StrictGrowthOfTheGuaranteedCliqueExponent is an unsolved workspace with no verified solution. The vibemathing repo page claims no result.
- Ivaj1 reports a Lean proof that a positive answer for any single p in 4..14 implies Erdős Problem 159 (R(C4,K_n) ≪ n^{2−c}). My searches found no proof or disproof of 159. A full 'yes' covers p=4, so it would settle 159.

## not checked
- erdosproblems.com pages for 667 and 159 and their comments, per the robots rule (one search result showed only a snippet for 159).
- Proofs and Lean code in the Ivaj1 repos, Yu's preprints and the erdosproblemaday report. I read summaries through a fetch tool and verified nothing.
- Zenodo 24733040 (Yu's square-root count), which the later Yu records appear to supersede.
- The linrock Solution.lean; lefttosolve2 PRs 144937, 205151, 282386 and 323637 and the merged sub-lemma PRs (assumed to be reductions, sub-lemmas or proof shortenings from their titles); the vibemathing result-library folder.
- The original Erdős–Faudree–Rousseau–Schelp and Erdős 1997 texts, and MathSciNet or zbMATH citation chains.
- Bradač's preprint beyond its arXiv abstract. It is unreviewed as far as I saw.

## known results
- c(p,q) is nondecreasing in q, and c(p, C(p−1,2)+1) = 1. In complement form, every p-set of F spans at most r = C(p,2)−q edges, and c is the exponent of the minimum independence number.
- c(p,q) ≤ (p−2)/(C(p,2)−q) by the Local Lemma.
- c(p,q) ≥ c(p−1,q)/(1+c(p−1,q)) for q ≤ C(p−2,2)+1, and c(p, C(s−1,2)+1) ≥ 1/(p−s+1).
- Bradač (arXiv:2605.28793, preprint): r(s,k) = k^{s−1+o(1)}, which gives c(p,1) = 1/(p−1). Ivaj1 uses it to claim c(p,q) ≤ 1/(p−q) for q ≤ p−2, hence a strict first step for p ≥ 4 (the p ≥ 5 Lean version assumes Bradač's bound).
- p=3 holds: c(3,1)=1/2 and c(3,2)=1.
- p=4: c(4,1)=1/3, c(4,2)=1/2, c(4,4)=1, and 1/2 ≤ c(4,3) ≤ 2/3. c(4,3) is the independence exponent of {C3,C4}-free graphs.
- Strict steps claimed (unreviewed): at q=C(p−2,2) and q=C(p−1,2) (erdosproblemaday); at c(p,q−1)<c(p,q) with q=C(p,2)−(p+m−3) for every divisor m≥2 of p−1 (Ivaj1, Lean).
- Yu (AI-written, not human reviewed): Ω(p^{2/3}) strict adjacent increases for p≥17 and Ω(√p log p) by a second family. These locate increases inside windows, not at specified steps.
- Ivaj1 (hand proof): a cleaning lemma for short cycles gives the cross-parameter equality γ(6,6)=γ(4,3) and an equivalence for p=5.

## failed approaches
- Local Lemma upper bound plus neighbourhood recurrence: for p−s+1 ≥ 3 the upper bound does not drop below the lower threshold, so it gives no further strict gaps.
- Iterating the recurrence only reproduces the 1/(p−s+1) thresholds.
- Exhaustive census of H(n;4,3) up to n=15 (value ⌈n/3⌉): finite data cannot give a power saving in the exponent.
- Window methods (Yu) count increases but cannot say which adjacent step is strict, and they cover a vanishing fraction of the roughly p²/2 steps.
- At p=4 the q=2 to q=3 step needs α ≥ n^{1/2+ε} for girth-5 graphs. This is tied to Erdős Problem 159, where no power improvement is known.

## tractability
2

## attack
A full proof is effectively out of reach, since it would settle Erdős 159. The realistic targets are a disproof at larger p, or new strict steps. These ideas are mine and untested.

1. **Disproof by equality of exponents, without computing them (most worth trying).** The goal is some p and r ≥ p−1 where the (p,r) and (p,r+1) local-sparsity classes have the same independence exponent. Use cleaning: show that every extra dense configuration allowed at r+1 can be removed, or forced into o(n) vertices, without changing the exponent. Ivaj1's γ(6,6)=γ(4,3) shows cleaning can give exact equalities across parameters. Enumerate by computer, for p up to about 12–20, the minimal forbidden families after cleaning, and look for adjacent r with identical cores. Steps already proved strict can be skipped. Obstacle: cleaning usually changes the effective p or r. One coincidence at the same p is needed, and heuristics suggest most or all steps are strict.

2. **Extend the sharp strict steps beyond divisors of p−1.** The known steps arise where the Local Lemma bound (p−2)/r meets a structural lower bound exactly. For other r, try an LP or discharging optimisation over mixed local structures (trees, cycles, theta graphs) to get a fractional lower-bound exponent. Alternatively, improve the upper bound with a random algebraic or Bradač-style construction in place of the Local Lemma. Obstacle: the lower bounds lose integer rounding, and no general construction is known to beat the deletion exponent for these mixed families.

3. **Unconventional: import the recent algebraic and Ramsey lower-bound constructions.** Apply Bradač's construction, or the Erdős–Rogers follow-up (arXiv:2609.37987), to the intermediate q near C(s−1,2)+1. These could pin c(p,q) = 1/(p−s+1) exactly on whole families and so force strict steps at their boundaries, as already happens at the first step. Obstacle: one must check that the construction satisfies the stronger condition on every p-set, not just K_s-freeness in the complement.
