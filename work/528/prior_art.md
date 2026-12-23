# Prior art for Erdős Problem 528

## verdict
open

## evidence
- teorth/optimizationproblems constant 38a (https://teorth.github.io/optimizationproblems/constants/38a.html) says the exact square-lattice value is not known. It quotes Slade that μ is not known in any dimension d ≥ 2. It lists only bounds and numerical estimates.
- Erdős Ledger (https://erdosledger.com/problems/528, a page fetched and summarized) marks the problem Open and lists no claim of an exact C_k. Its claims are bounds, subexponential corrections or the large-k expansion.
- arXiv:2612.12470 (ZeHua Lu, v2, 14 Dec 2026; abstract page only) bounds log(c_n/μ^n). It does not determine μ.
- 1337isnot1337/solved-conjectures issue 2462, despite its 'exact value' title, says the value is open. Its merged work gives only finite algebraic bounds, and the claim on the issue was released on 22 Dec 2026.
- Web searches for a 2025-2026 exact or closed-form value of the Z^2 connective constant found none.
- The status.json leads, judged by their descriptions, are bounds, expansions, limit-existence formalizations or sub-lemma PRs. None is described as giving C_k exactly.
- Trivial case: C_1 = 1, since f(n,1) = 2. The open content is k ≥ 2, where 'determine' means an exact evaluation. A numerical approximation algorithm does not count in the usual reading.

## not checked
- The plasma-ai claim pages, the lefttosolve2 PRs and issues, the vibemathing and AItoBit repos, and formal-conjectures PR 7077 and issue 771 were not opened. They were judged from their titles and descriptions in status.json, the ledger summary covering only some of them.
- None of the 2026 bound certificates (Tomar, Tiruviluamala, Wright and others) was verified or replayed.
- The full text of Lu's paper and of the Jacobsen-Scullard-Guttmann paper was not read. The specific polynomial that paper ruled out was not confirmed from a primary source.
- Dedicated searches for new rigorous bounds with k ≥ 3 were not done. The k ≥ 3 figures below are from memory.
- Zenodo, viXra and similar repositories were not searched directly, only through general web search.
- erdosproblems.com was not opened, as instructed.

## known results
- The limit exists by submultiplicativity (Hammersley-Morton). Trivially k ≤ C_k ≤ 2k-1, and C_1 = 1.
- Square lattice, established bounds: lower 2.62002 (Conway-Guttmann 1993) and 2.625622 (Jensen 2004); upper 2.679192495 (Pönitz-Tittmann 2000) and 2.662342426 (Couronné 2022, arXiv:2211.16146).
- Square lattice, unrefereed 2026 candidates: lower up to about 2.6333185 (Tiruviluamala; also 2.6273856 from Numaro) and upper 2.6586513 (Tomar).
- Numerical estimate, not a proof: μ(Z^2) ≈ 2.63815853032790(3) (Jacobsen-Scullard-Guttmann 2016, arXiv:1607.02984). The same paper reports that an earlier conjectured value fails in the 12th digit.
- Large k: C_k = 2k-1 - 1/(2k) + O(1/k^2) (Kesten 1964). There is an asymptotic expansion in 1/(2k) with integer coefficients, extended by Clisby-Liang-Slade 2007. This is not an exact value for any k.
- From memory, not re-checked: for Z^3, about 4.572 ≤ μ ≤ 4.7387 (Hara-Slade-Sokal lower, Pönitz-Tittmann upper), with a numerical value of about 4.68404.
- The only comparable exact value found is for the hexagonal lattice, sqrt(2+sqrt 2) (Duminil-Copin and Smirnov). It does not transfer to Z^k.

## failed approaches
- Guessing a simple algebraic value for Z^2: the known conjectured value was ruled out numerically in the 12th digit (Jacobsen-Scullard-Guttmann 2016).
- The parafermionic-observable method that works on the hexagonal lattice depends on an integrable weighting. On Z^2 it reaches special weighted models (Glazman), not uniform self-avoiding walk.
- Bridge and transfer-matrix lower bounds and forbidden-loop automaton upper bounds converge slowly, at exponential cost. They give intervals, never an exact value.
- The lace expansion and 1/(2k) expansion give asymptotics in high dimension only. The series is not expected to converge, so it gives no closed form.

## tractability
1

## attack
Solving the problem as stated, an exact C_k for k ≥ 2, is a famous barrier. It is not a yes/no statement, so there is no counterexample to search for. The only extreme case, k = 1, is trivial and settles nothing else. The lines below could at best give partial results.

1. Tighten the rigorous interval for k = 2 or 3, using better bridge-concatenation certificates below and larger forbidden-loop automata (with symmetry reduction and sparse Perron-vector certificates) above. The obstacle is exponential state growth and slow convergence. Many people submitted such improvements in late 2026, so novelty is fragile. The k ≥ 3 bounds may be less crowded, but that was not checked.

2. Look for an exactly solvable structure: search by computer for local weightings of Z^2 walks that admit a discretely holomorphic observable, then try to compare them with the uniform weight. The obstacle is that the known integrable families do not contain uniform self-avoiding walk, and no monotonicity argument is known to bridge the gap.

3. Unconventional: aim for a negative result. Use high-precision series and numerics to exclude algebraic values of μ(Z^2) up to a given degree and height, or look for a rigorous obstruction from the self-avoiding walk generating function (non-D-finiteness). The obstacle is that numerical exclusion is not rigorous without provable error bounds, which are far weaker than the 14-digit estimates, and irrationality of μ is out of reach of current methods.
