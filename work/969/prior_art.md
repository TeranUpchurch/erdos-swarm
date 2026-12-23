# Prior art for Erdős Problem 969

## verdict
open

## evidence
- The problem asks for the true order of magnitude of E(x)=Q(x)-(6/pi^2)x. The Ledger page says 'The full question remains open'. Lefttosolve and the Lean file formal-conjectures 969.lean leave the main theorem erdos_969 with answer := sorry, and only the two weaker variants are marked solved.
- Solved variants only: E(x)=o(sqrt x) (from the prime number theorem) and E(x)=Omega(x^{1/4}) (Evelyn-Linfoot 1931). The Lean proofs of Evelyn-Linfoot (formal-conjectures PR 8351, ChironTheCentaur repo, Niedzielski Palomar entry) cover this lower bound only, so they are not a full answer.
- Mossinghoff-Oliveira e Silva-Trudgian (Math. Comp. 2021, arXiv 1912.04972): liminf E/x^{1/4} < -3 and limsup E/x^{1/4} > 3. Their computation shows -1.12543 x^{1/4} < E(x) < 1.11653 x^{1/4} up to 10^18. This is a refined lower bound plus numerics, with no upper bound.
- The best upper bound is H.-Q. Liu, J. Number Theory 159 (2016) 202-222, 'On the distribution of squarefree numbers'. It gives E(x)=O(x^{11/35+eps}) under RH, improving Jia's 17/54. The Ledger entry is marked 'claimed', but it is a partial result: 11/35 is about 0.314 and the conjectured exponent is 1/4. Unconditionally the best bound is still Walfisz-type, x exp(-c (log x)^{3/5}(loglog x)^{-1/5}). A later paper on square-free numbers in short intervals calls O(x^{1/4+eps}) 'open even conditionally on RH', citing Liu.
- The 'plasma-ai 2015_01_01_liu.md' claim page is the same Liu result, which I take to be a partial result. I did not fetch it.
- The Lefttosolve and OMA batch PRs (265710 and others) contain a Lean file for the main problem with a strange 'answer' g(n)=4W^6+log(1+sum exp|L(T,i)|). It is built from zeta values at real points, is stated to identify no power or log law, and has hypotheses H1-H3 as assumptions. I only read part of the diff and the PR is open and unmerged. It is not a credible answer, and the 'asieke sent a proof' note on lefttosolve has no visible content. I count neither as a claimed full solution.
- The erdosproblemaday.com working report (AI-generated, labelled PARTIAL, unverified) says the problem is open and finds no post-Liu improvement. It reduces the RH upper bound x^{1/4+eps} to a Mobius-weighted sawtooth sum S(x) = O(x^{1/4+eps}). It notes an off-by-one in the 2021 paper's extremizer prose.
- The lean4human repo (Dec 14 2026) only poses 'does RH imply E(x)=O(x^{1/4+eps})' and has no proof. The vibemathing repo is an empty scaffold. arXiv and web searches for 2025-2026 papers found no improvement on Liu's 11/35 and no proof of O(x^{1/4+eps}) or of Omega(x^{1/4}) being sharp.

## not checked
- Full text of the OMA PR 265710 Erdos969 Lean file (only the first 100k of 236k characters were read), including the final theorem statement.
- The content of the asieke submission on lefttosolve and the other open OMA batch PRs (298294, 326365, 225544, 226008).
- The text of Liu 2016 itself and the plasma-ai claim page.
- Meng's explicit conjectured maximal order (the arXiv abstract does not state it) and any RH-conditional or unconditional improvements on Walfisz's error term beyond what is recalled here.
- MathSciNet/zbMATH, and arXiv listings from the last few weeks beyond keyword searches.
- The erdosproblems.com page, which the rules prohibit opening.

## known results
- Evelyn-Linfoot 1931: E(x)=Omega(x^{1/4}) unconditionally. A Lean proof exists (formal-conjectures PR 8351).
- Mossinghoff-Oliveira e Silva-Trudgian 2021: the normalized E(x)/x^{1/4} exceeds 3 in absolute value infinitely often in both signs, but stays within about 1.13 up to 10^18.
- Under RH, Liu 2016 gives E(x)=O(x^{11/35+eps}), improving Jia (17/54).
- Unconditional: Walfisz/Vinogradov-Korobov type bound, x exp(-c (log x)^{3/5}(loglog x)^{-1/5}). The prime number theorem gives o(sqrt x) elementarily.
- Meng (arXiv 1408.0429): under RH and extra hypotheses (including simple zeros and a bound on negative moments of zeta'), e^{-y/4}E(e^y) has a limiting distribution. He conjectures a maximal order heuristically.
- Conjectured truth: E(x)=O(x^{1/4+eps}), with Omega(x^{1/4}) known, so the 'order' would be x^{1/4+o(1)}.

## failed approaches
- Pure RH methods give only sqrt-type cancellation for Mertens-type sums. The working report says the Mobius-weighted sawtooth sum S(x) needs square-root cancellation against nonlinear reciprocal-square phases (sum of mu(d) psi(x/d^2)), and RH controls only the untwisted Mertens sums. The exponent gap 11/35 vs 1/4 (9/140) remains. Jia (17/54) and Liu (11/35) used exponential-sum and van der Corput/Vaaler-type technology for the sawtooth sums, and each improvement was small.
- The RH-conditional route also needs control of how the zeros affect the sum. Mean-value results (Meng) need unproved simple-zero and negative-moment hypotheses on zeta'. They only give a distribution and a heuristic maximal order, not a bound.
- Brute-force computation up to 10^18 cannot settle the asymptotic order. The extremes near 1.13 x^{1/4} are far below the proved lim sup >3, so the true size is not visible. Extending the range is very costly.

## tractability
1

## attack
The only plausible line is under RH. Write E(x) = -sum_{d<=sqrt x} mu(d) psi(x/d^2) + O(1) and split d into short dyadic ranges. Use Vaaler/van der Corput exponential sums on sum mu(d) e(h x/d^2), and feed in RH-strength bounds on twisted Mobius sums, beating Liu's exponent 11/35 toward 1/4. The obstacle is that RH only gives square-root cancellation for the untwisted Mertens function. Getting it for Mobius sums twisted by the nonlinear phases e(h x/d^2) is the same difficulty that stalled Jia and Liu. An unconditional x^{1/4+eps} bound would imply much more than RH, so it is out of reach. No new idea is in sight, so I would not attempt the full question. The only approachable pieces are small: a rigorous formalization of Liu's bound, or verifying and tidying the 2021 computational constants.
