# Prior art for Erdős Problem 322

## verdict
unsure

## evidence
- The statement asks, for k≥3, for the order of growth of r_{k,k}(n) and whether r > n^c infinitely often. It is not clear whether this is per k or for all k.
- k=3: Mahler (1936) gave infinitely many n with at least about n^{1/12} representations as a sum of three cubes. This answers yes for k=3 and disproves Hypothesis K for cubes. The Ledger lists it as accepted/proved, and the primereboot summary of the problem says the same.
- k≥4: the classical lower bound is exp(c log n / log log n) (Erdős and Chowla, 1936). No unconditional n^c lower bound is known. I did not find an unconditional upper bound n^{o(1)} either.
- Ledger report of 2026-12-15 (flost21/erdos-322-review, which I read): an AI-generated draft claims that for k=4 the count is O(n^ε) for every ε>0, conditional on a Vojta-type (strong Bombieri–Lang) input. It is unverified, the author flags Lemmas 4–6 as possible failure points, and it explicitly does not settle all exponents. A local lemma over Q_2 is checked in Lean, but the global deduction is not.
- Ledger reports also list a preprint for k≥4 with k+1 prime (subpolynomial bound, conditional on a truncated Vojta inequality, credited to GPT-6.3 Astra, no formal verification) and a 'Sam' Lean result for k=4 that I could not inspect. I could not confirm whether that Lean result assumes Vojta as a hypothesis. A Vojta-conditional Lean theorem would not settle the problem.
- Davidson and Wooley (per the flost21 draft) have weaker results under weak Bombieri–Lang.
- Many lefttosolve2/open-math-agents PRs exist for Erdos322. These look like AI-generated Lean attempts. I did not open them.

## not checked
- The Sam/Conjectures.io Lean proof: whether it is unconditional or takes Vojta as an assumption.
- The hexagonmath.org preprints 2612.02325 and 2612.02499. I did not fetch them and could not confirm they exist.
- The plasma-ai Mahler claim page.
- The lefttosolve2 PR contents.
- The vibemathing repo.
- arXiv for Davidson–Wooley or any other paper from the last few weeks.
- The datacite source, which timed out. I did not retry it.
- Whether the intended reading of the problem is for all k or for each fixed k.

## known results
- Mahler 1936: sums of three cubes have at least about n^{1/12} representations for infinitely many n. This settles k=3 affirmatively.
- Erdős and Chowla 1936: for all k≥3, infinitely many n have at least exp(c log n / log log n) representations.
- Hardy–Littlewood Hypothesis K (count is n^{o(1)}) is false for k=3. Hypothesis K* (mean-square bound) is conditional for k=3 (Hooley) and open for k≥4.
- Conditional (unverified): Vojta/Bombieri–Lang-type input would give n^{o(1)} for k=4 and for k≥4 with k+1 prime. That would mean the answer is no for those k.

## failed approaches
- Mahler's method of using a polynomial identity or parametrised family with many representations is specific to cubes. It does not generalise to k≥4, where no such parametrisation is known.
- Unconditional upper bounds n^{o(1)} for k≥4 are blocked by the lack of control over rational points on the relevant high-degree varieties, which is why the claims rely on Vojta or Bombieri–Lang.
- Counting arguments (circle method, Waring-type) give only the average order and no pointwise n^c bound.

## tractability
1

## attack
1) Check whether the claimed k=4 conditional argument has gaps, in particular Lemmas 4–6 of flost21/erdos-322-review. Even if it is right, it is conditional on Vojta, so it does not settle the problem. 2) Search for a counterexample to n^{o(1)} at k=4, meaning an infinite family with n^c representations of n as a sum of four fourth powers. Use lattice or elliptic-curve and K3-surface constructions. For x^4+y^4+z^4+w^4=n, look at the genus-1 and rank-growth structure of curves on the surface. This is blocked because Vojta would forbid it, and every known parametric family gives only a log-type count. 3) Unconventional: go for k=5 or 6, where there are more variables relative to the degree. Look for an algebraic identity with a large symmetric group and a multi-parameter family, then count lattice points by a sieve. The obstacle is that the family must have dimension large enough to beat the n^{o(1)} that the conditional results predict, and those results suggest none exists at k=4 and k with k+1 prime. A decisive step would be to identify exactly which hypothesis the unverified Lean result assumes, since that determines whether the problem is effectively resolved. I score this at 1 because a full answer would settle a long-open question, or at best depends on Vojta."]
