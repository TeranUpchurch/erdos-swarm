# Prior art for Erdős Problem 1053

## verdict
open

## evidence
- Zenodo 24729999 (Yi Yu, AI-generated, unreviewed): bounds k = O((1+H)e^H) (B=1) / O(e^{bH}) in terms of the exceptional-prime sum H. The abstract says 'The full problem remains open.' It is conditional on H and does not show k=o(log log n) in general.
- Zenodo 24730006 and 24714397 (same author): k ≤ C_B exp((B+1)H_B) log log log n for fixed B, where H_B = sum 1/p over p^(B+1)|n. So k=o(log log n) holds only along families with bounded H_B. Both say the unrestricted problem remains open.
- GitHub 1337isnot1337/solved-conjectures issue #1201: an automated 'worker' claimed the full conjecture on 2026-12-01 and released the claim on 2026-12-02 (the issue has a 'claim-released' label). It states 'The full conjecture remains open' and 'no full #1053 result to publish'. Partial results only: the case where all exponents are equal and even, bounds on large primes, and an obstruction construction.
- jbasdekis7/erdos-1053-multiperfect-lean: Lean proofs for flat multiperfect numbers (k ≤ 4) and restricted cases. It says #1053 'remains open'. lluiseriksson repo: Lean barrier lemmas and data. It does not resolve the problem. vibemathing repo: an empty candidate scaffold.
- erdosproblemaday.com/report/1053 (AI working report, marked PARTIAL): #1053 is equivalent to sum_{p≤log n, p∤n} 1/p → ∞ along multiperfect n. The missing step is a 'quantitative factor-chain' lemma. Robin/Mertens machinery gives only k=O(log log n).
- lefttosolve2/open-math-agents PRs (merged and open) have titles with R1/H1/H2 suffixes (reductions and hypotheses). The pages show no theorem text, and the problem is not marked solved. The #73313 page shows only metadata. The open sub-goal named in the lluiseriksson repo is a bound of the form 2^(2^(Ck)) ≤ n.
- Web searches found no arXiv paper or other report that proves or disproves it. Erdős's conjecture is attributed to Guy, Unsolved Problems in Number Theory, B2.

## not checked
- The Lean files inside the lefttosolve2/open-math-agents PRs. I could not read the diffs, so I cannot rule out a formal proof with hypotheses hidden in the files. The PR pages carry no claim of full resolution.
- arXiv:2609.25050 (FrontierMath Erdős). The PDF was unreadable, so I do not know whether it mentions #1053.
- The Zenodo preprints' full text. I relied on the fetched abstracts.
- The research/ markdown files in the 1337isnot1337 repo.
- Luca–Varona, Pomerance 1975, Zeraoulia 2021, Paseman 2016, Bilu–Gun–Hong and the Flammenkamp archive. I did not read them. I only saw them cited.
- Whether erdosproblems.com itself changed the status (not opened by rule). The Teorth erdosproblems yaml could not be rendered.

## known results
- Robin-type bound: σ(n)/n ≤ e^γ log log n + O(1/log log n), so k = O(log log n) always holds.
- Erdős 1956 and Kanold: multiperfect numbers have density 0. Hornfeck–Wirsing: counting bounds. Wirsing 1959: the count up to x is at most exp(O(log x / log log x)).
- k-perfect numbers are known for k ≤ 11. There are 14 multiperfect numbers up to 10^8, and no squarefree one besides 1 and 6.
- Flat multiperfect numbers (2^a times odd squarefree) have k ≤ 4 (Lean claim, unreviewed).
- Equivalence: k=o(log log n) iff sum_{p≤log n, p∤n} 1/p → ∞ along multiperfect n (AI report).
- Conditional bounds in terms of the sum H_B of 1/p over primes with p^(B+1)|n (AI-generated preprints, unreviewed).

## failed approaches
- Mertens/Robin machinery gives only O(log log n) and cannot give the needed little-o.
- Sparsity results (Erdős, Hornfeck–Wirsing) control how many multiperfect numbers exist, not the abundancy of each.
- The squarefree restriction does not work, because squarefree near-extremizers cannot be multiperfect.
- Strong connectivity alone cannot yield a proof (construction from issue #1201).
- Finite computation cannot decide an asymptotic statement.
- Bounds in terms of H_B fail for numbers with large exponents on many small primes.

## tractability
2

## attack
The best line is the equivalent prime-sum form. For multiperfect n, show that sum_{p≤log n, p∤n} 1/p → ∞. Combine the valuation identity v_q(σ(p^a)) ≥ v_q(n) with a closure/chain argument: if almost all small primes divide n, then the many primes q|n with large v_q(n) force large σ(p^a) factors, and those force further primes, which pushes n up. The obstacle is controlling exponents. High-exponent primes make H_B large, and the current conditional bounds cannot handle that case. The Zenodo preprints also lack an argument that H is small. Large k needs very many small primes, and the problem is to turn that into a size contradiction. Cyclotomic and primitive-divisor tools such as Zsigmondy and Bilu–Hanrot–Voutier are the plausible new input.
