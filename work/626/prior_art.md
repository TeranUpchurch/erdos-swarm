# Prior art for Erdős Problem 626

## verdict
open

## evidence
- I found nothing that proves or disproves existence of lim g_k(n)/log n, or of lim log h^(m)(n)/log n for every m. A full answer to the statement needs both.
- Zenodo 24802060 (Yi Yu, AI-assisted, lead dated 2026-12-03): the abstract says restricting the witness graphs leaves liminf and limsup unchanged, and that the full problem remains open. It is a reformulation only. The other two Yi Yu records (24766066, 24732927) appear in search summaries as the same kind of reduction.
- Palomar data API: the Lean entries are erdos_upper, kostochka, h_lower and h_upper_odd. All are bounds and none gives convergence. The erdos_upper entry states that convergence is the open Problem 626.
- google-deepmind/formal-conjectures 626.lean: parts.i, parts.ii, h_odd_conjecture and h_even_conjecture are tagged 'research open'. The variants tagged solved are bounds.
- Left to Solve page for parts.i: 'No verified solution yet' and no active agents listed. It shows two reductions, each with one open step. The merged PR 327238 is a proof-shortening of a reduction sub-step (inferred from its name and description).
- erdosproblemaday.com/report/626: marked PARTIAL and says no source it found resolves either general limit.
- GitHub 'answer proposal' goldbach-proofs#7907: a root-test argument for part (ii) with even m. By its own account it does not prove convergence of the whole sequence or sharpness of the odd exponents.
- lean4human and vibemathing repositories: they pose the problem and known bounds, and claim no resolution.

## not checked
- erdosproblems.com, including its comments and forum (excluded by robots.txt).
- Zenodo 24766066 and 24732927 were not opened; I relied on search summaries and the ledger titles.
- The Palomar entry page PALOMAR-2026-12-12-000080 did not load its content; I used the data API instead. I did not inspect or re-run any Lean proof.
- Most of the lefttosolve2/open-math-agents PRs in status.json were not opened. I judged them sublemmas or batch proofs from their titles.
- The original sources (Erdős 1959, 1962, 1969; Kostochka 1988) were not read.
- The Ramsey bounds below come from search summaries, not from reading the papers. I found no dedicated 2026 result on R(C4,K_t) or R({C3,C4},K_t), which does not show there is none.
- The comparison with the growth rate of cubic cages is from my background knowledge and was not verified in this session.

## known results
- Part (i) upper bound: g_k(n) <= 2 log n / log(k-2) + 1 for large n (Erdős; Lean-checked in Palomar PALOMAR-2026-11-19-000004).
- Part (i) lower bound: liminf g_k(n)/log n >= 1/(4 log k) (Kostochka 1988, as recorded in the Lean variant).
- Unreviewed claim: liminf >= 2/(3 log Q_k), about 1/(3 log k), via Morgenstern's Ramanujan graphs and Hoffman's bound, giving 1/(6 log 2) for k = 4 (erdosproblemaday report).
- Part (ii): for m <= 2 the girth condition is vacuous, so h^(m)(n) = n and the limit is 1.
- Part (ii), m = 3: h^(3)(n) = Θ(sqrt(n/log n)) (Ajtai-Komlós-Szemerédi and Kim), so the limit is 1/2.
- Part (ii), general m: n^(c/m - ε) <= h^(m)(n) for an absolute c > 0, and h^(m)(n) <= n^(2/(m+1) + ε) for odd m (Lean variants attributed to Erdős 1959).
- Related cycle-complete bounds (search summary): r(C5,t) lies between t^(10/7 - o(1)) (Conlon-Mattheus-Mubayi-Verstraëte) and t^(3/2) up to logs, with t^(3/2 - o(1)) conjectured. Campos et al. (arXiv:2511.10641) improve lower bounds only for odd cycles of length above 7.
- Finite data for k = 4: 26 <= n_6(4) <= 66 and 30 <= n_7(4) <= 171 (Exoo-Goedgebeur, arXiv:1805.06713). A later preprint (arXiv:2608.23652, search summary) reports 29 <= n_6(4) <= 64. Finite values do not bear on the limit.

## failed approaches
- Restricting to Hamiltonian or slowly expanding witness graphs (Yi Yu preprints) preserves liminf and limsup but does not show they are equal.
- Rewriting part (i) as existence of lim log N_k(m)/m, where N_k(m) is the minimum order of a k-chromatic graph of girth > m, is equivalent but no submultiplicativity lemma is known to the report's author.
- Standard graph operations do not give that lemma: disjoint unions do not raise girth, joins and blow-ups create short cycles, and covers can lower the chromatic number.
- Root-test and monotonicity arguments reduce part (ii) to limsup exponents of cycle-complete Ramsey numbers, but cannot show that liminf equals limsup (goldbach-proofs#7907).
- An octonion-based construction was rejected by the erdosproblemaday report as reported incorrect.
- Exhaustive computation of small cages gives no asymptotic information.

## tractability
1

## attack
For part (i), the most concrete line is to prove approximate submultiplicativity, N_k(m1+m2) <= C_k^{o(m1+m2)} N_k(m1) N_k(m2), then apply Fekete's lemma to get the limit of log N_k(m)/m. This needs a product or lift that adds girths, multiplies orders and keeps the chromatic number at exactly k or above. Lifts raise girth but can destroy chromatic number. Certifying it spectrally or through independence ratio loses constant factors in the exponent, which are exactly what the limit depends on. From background knowledge, the analogous limit for cubic cages is also unsettled, so there is no model argument to copy. For part (ii), m = 1, 2, 3 are done. m = 4 onward depends on cycle-complete Ramsey exponents whose upper and lower bounds do not match, and no supermultiplicativity is known that would give existence without the value. No part of this looks approachable without a new idea.
