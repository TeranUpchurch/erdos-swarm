# Prior art for Erdős Problem 430

## verdict
open

## evidence
- Problem 430 is equivalent to Erdős–Eggleton–Selfridge question #385(i): F(n)>n for all large n, where F(n)=max{m+p(m): m<n composite} and p(m) is the least prime factor. Every term of the sequence is prime iff F(n)<=n (Malek, Prop. 1; Adenwalla's observation; teorth/erdosproblems PR #440).
- Malek, arXiv-style hexagon:2612.00213v1 (read in full, 8 pages, primarily AI-generated, Lean-checked): proves only almost-all results. F(n) < n+(1-eps)sqrt(n) has density zero, with exceptions O(X (log X)^-A). The paper says explicitly that #430 and the pointwise question 'remain open; parity barrier'. The ledger leads for this paper are partial results.
- Tong, hexagon:2611.01517v1 (abstract only): almost-all results with exceptions O(N (log N)^-A). It states that F(n)>n for all large n is open.
- Gafni–Tao (arXiv:2508.06463), as read in Malek's paper (not fetched directly): implies F(n)>n for all but O(X/log^2 X) n<X. This is almost-all only.
- Bad n (F(n)<=n) are OEIS A322293: 100 terms below 1e8, the largest 267680. Malek's paper reports searches finding no further bad n up to 1e11 (L. Jack) and about 1.0011e12 (user Aleksanndr_NFA). It also reports exact F(n) for all n<5e11. Erdős conjectured finiteness. A bad n must be q+1 with q prime, so the bad n have density zero.
- GitHub lefttosolve2/open-math-agents PRs: #17888 is explicitly a reduction of 430 to an open hypothesis H1 about semiprimes just below a shifted prime, not a proof. I could not see the Lean source for #212072 or #333626. Their nested names (R1.H1.R1.H2 etc.) look like decomposition sub-lemmas. The page does not show them to be a full proof. The Malek paper, dated after these PRs, still calls the problem open.
- Tao's 2024 blog post and comments: the problem seems to need a parity-problem advance that at least excludes Siegel zeros, and RH alone is not enough. It would follow from a semiprime Cramér-type conjecture: for some 2<u<3, gaps between semiprimes with both prime factors in [x^(1/u), x^(1-1/u)] are o(x^(1/u)).

## not checked
- erdosproblems.com, including the problem page and forum (excluded by rule). I only have the forum's content second-hand through Malek's paper.
- Lean sources behind lefttosolve2/open-math-agents PRs #212072, #198534, #285793, #333626 and #291245. The pages did not show the theorem statements. I could not rule out a Lean file with hidden hypotheses or sorry, though a full resolution would be hard to square with Malek's 2 Dec 2026 statement that the problem is open.
- The last ~8.7k characters of Tao's blog post (a final comment or two) and the full text of Tong's paper.
- arXiv and Google Scholar for papers after 2 Dec 2026. Web search found nothing new, but the search was shallow.
- Zenodo records 24721152, 24705771 and 24701652 (other Malek 385 papers). The search snippets describe them as written proofs, AI-reviewed, without Lean, and I did not open them. They appear to be almost-all or primorial-progression results.
- The vibemathing repo contents beyond its README. It makes no claim of a solution.
- I did not independently re-verify the cited Gafni–Tao almost-all implication.

## known results
- Equivalent to #385(i): F(n)>n for all sufficiently large n.
- Almost-all: exceptions O(X/log^2 X) from Gafni–Tao. This is improved to O(X(log X)^-A) by Malek and Tong, with the sqrt(n) margin (1-o(1))sqrt(n), the best possible scale since F(n)<n+sqrt(n).
- Computational: exactly 100 bad n up to at least 1e11, and none found up to about 1e12. The largest bad n is 267680. A bad n must be q+1 with q prime.
- Conditional: a semiprime-gap (Cramér-type) conjecture would give the result. Tao describes the parity problem and Siegel zeros as the barrier. RH is not enough.

## failed approaches
- Sieve methods. They stall at the parity problem: sieving cannot guarantee a semiprime or an x^(1/2)-rough composite in every short window, and Siegel zeros are a potential counterexample mechanism (Tao 2024).
- The variance/CRT method (Malek Thm 4) stops near threshold o(log X), because it counts over periods of the primorial z# and discards n for which some n-j is prime.
- The analytic almost-all method (Dirichlet polynomials, mean value theorem, Vinogradov–Korobov) gives only density-zero or O(X(log X)^-A) exceptions. Malek says it cannot handle individual n: finding a semiprime pk in every interval [n-h,n) is a binary problem of the same difficulty as the original.
- RH or GRH alone. Tao says they do not suffice.

## tractability
1

## attack
The best concrete line is to reduce to a short-interval semiprime statement. For prime q=n-1, one needs a composite m in [n-h, n) with p(m) > m'-dependent threshold. By Malek's Prop. 1(2), it is enough to find a prime p<sqrt(n) with p not dividing n and floor(n/p) having all prime factors >= p, for example floor(n/p) prime. The unconditional version would need semiprimes pk, with p close to sqrt(n), in EVERY window [n-h, n), h about eps*sqrt(n). That is a parity-type problem. Small excluded sets (almost-all) are already done. Going from density zero to the empty set for large n would need a sieve with a parity-breaking input, such as Type II bilinear estimates strong enough to hit every interval, or a ruling-out of Siegel zeros. No known route. The only realistic contribution is computational, extending the search above 1e12 or sharpening the exceptional set. Neither resolves the problem.
