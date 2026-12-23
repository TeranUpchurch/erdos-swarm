# Prior art for Erdős Problem 813

## verdict
answered_or_claimed

## evidence
- Upper half claimed on 2026-12-19: Abhigita Kalaiyarasan (with GPT-6.3 Astra and GPT-6.2) states h(n) <= n^(1/2 - 10^-14) for all large n. Source: https://erdosproblemaday.com/day/813-seven-vertices-triangle-clique-number-polynomial-saving-lean-rebuilt
- That page reports an independent Lean rebuild (9,298 jobs), a fresh kernel replay, only the standard axioms, and a bridge file proving Formal Conjectures' erdos_813.variants.upper. I read the page and the verification folder's listing and README as summarised by the fetch tool. I did not run or inspect any Lean.
- Lower half: Bucic and Sudakov (arXiv:2007.03667; Combinatorica 43, 2023) give h(n) >= n^(5/12 - o(1)) by taking complements. Since 5/12 > 1/3, this settles the c_1 clause.
- Together the two results answer the exact 'do there exist c1, c2 > 0' question with yes. The Formal Conjectures statement of erdos_813 has the same quantifiers and ranges as statement.md.
- Erdos Ledger (https://erdosledger.com/problems/813) records both power savings but still labels the problem Open, because the sharp growth rate is unknown. The request to 'Estimate h(n)' therefore remains unsettled; only the specific yes/no question is claimed.
- Caveats on the claim: no human referee; the reviewers did not read the manuscript line by line; the manuscript's spherical block differs from the finite block used in the Lean; no public link to the author's source or manuscript was found on the page or in the README; Formal Conjectures main still marks variants.upper as open.

## known results
- Erdos-Hajnal (cited in Erdos 1991): n^(1/3) << h(n) << n^(1/2). A Formal Conjectures issue (#8461, seen only in status.json) says the log-free O(sqrt n) upper bound has no accessible proof and that O(sqrt(n log n)) is what can be proved. The new claim would imply O(sqrt n) anyway.
- Bucic-Sudakov, refereed: h(n) >= n^(5/12 - o(1)).
- Unrefereed lower bound: Davis (with OpenAI Codex), h(n) >= c n^(8/19), not formalised. The page gives no date; the ledger lists it as 2026-12-12.
- Unrefereed earlier lower bounds: n^(13/31) (Davis) and 23/55 (Demin, Zenodo 25079451), known here only through the ledger and Davis pages.
- Claimed, unrefereed upper bound: h(n) <= n^(1/2 - 10^-14) (Kalaiyarasan, Lean-checked according to erdosproblemaday).
- Special case: Yi Yu (Zenodo 24766991 / 24738234) claims square-root-type lower bounds when a common-neighbourhood matching parameter is bounded. Consequently a construction beating n^(1/2) needs that parameter to grow polynomially.

## failed approaches
- Lower-bound refinements (local Ramsey / average-degree arguments excluding K4 and the Moser spindle) have moved the exponent only from 5/12 to a claimed 8/19. None determines the true exponent.
- Constructions in which the complement's common-neighbourhood matching parameter stays bounded cannot reach a power saving below n^(1/2), per Yu's claimed result (unchecked).
- Bucic-Sudakov Question 4.2 is reported by erdosproblemaday as answered negatively by the new construction. I did not check this against the paper.

## tractability
1

## attack
Do not attempt the stated yes/no question: both halves are already proved or claimed. The worthwhile follow-up is verification: get Kalaiyarasan's source (commit d6beb3d) and manuscript, rebuild it against the Formal Conjectures upper statement, and reconcile the spherical-block versus finite-block discrepancy. Determining the true exponent of h(n), somewhere in [5/12 or the claimed 8/19, 1/2 - 10^-14], would be a different and much harder research problem. The obstacle is the wide gap between local Ramsey lower-bound arguments and a construction whose saving is tiny.

## not checked
- erdosproblems.com/813 was not opened, as instructed.
- Kalaiyarasan's manuscript and Lean source: no public link found, and nothing was built or replayed by me.
- No arXiv version of the upper-bound claim turned up in my searches. This was a few searches, not an exhaustive arXiv or citing-paper sweep.
- The Wang (July 2026) Zenodo record: the fetched page showed no abstract and I did not read the PDF, so I don't know whether it claims more than a framework.
- The Demin and Yu preprints, the lefttosolve pull requests and issues, the vibemathing and backlands420 repositories and arXiv:2604.20962 were not read directly.
- Erdos's 1991 source was not consulted to confirm the original wording.
