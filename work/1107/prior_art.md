# Prior art for Erdős Problem 1107

## verdict
open

## evidence
- Ledger page (erdosledger.com/problems/1107) says status Open, 'the full question remains open'; only special cases proved.
- r=2 is settled: Heath-Brown 1987/88 (Ternary quadratic forms and sums of three square-full numbers) shows every large integer is a sum of at most 3 squarefull numbers. lefttosolve/formal-conjectures 'variants.two' solved refers to this r=2 case only.
- Erdős Problem a Day report (White and Claude, 2026-07-29): status PARTIAL. Local obstruction ruled out (every residue class mod m is a sum of <=3 r-powerful numbers). Computed largest non-representable: r=3: 2,039 (to 1e7); r=4: 150,271; r=5: 449,560; r=6: 4,034,495; r=7: 41,892,928; r=8: 99,954,776 (to 1e8). No proof for r>=3.
- backlands420/erdos-1107-r-full-exceptions: exhaustive exceptions for r=7..10 up to 4e10 (r=10 largest 11,751,393,370); explicitly says open for r>=3, no settlement.
- Yi Yu Zenodo 24704265: sparse family of three-summand sums with finite-base restriction, asymptotic X^{1/k+1/l}/log^2 in every residue class; page says full problem remains open for r>=3; AI-pipeline preprint, unreviewed. The other two Yu preprints (24701292, 24715358) were not opened but the ledger lists them as claims and describes the problem as open.
- Web/arXiv search found no paper settling r>=3. Browning-Verzobio arXiv 2608.24512 (sums of three powerful numbers, a+b=c) is a different problem.
- vibemathing repo has no mathematical content.

## not checked
- Zenodo 24701292 and 24715358 full texts
- GitHub issue 328381 and PR 290305 contents (r=2 credit disputes, probably irrelevant to r>=3)
- nahrun1682/Erdos1107r2 and lean4human repo contents
- plasma-ai claim page
- Heath-Brown's original paper text
- Moroz's related work
- Whether any paper handles r+1 r-powerful numbers for r=3 via other methods (e.g. sums of four cubefull numbers)

## known results
- r=2: Heath-Brown, every large integer is a sum of at most 3 squarefull numbers (via ternary quadratic forms).
- r>=2: no local (congruence) obstruction to r+1 summands.
- Computations: last exceptions found for r=3..10 are finite and moderately small, which supports the conjecture; r=3 has 45 exceptions up to 1e7, the last being 2,039.
- Yu (AI-assisted, unreviewed): sparse-family asymptotics for three summands; does not give full coverage.
- Parametrization: every r-powerful number is a^r times a product of coprime squarefree b_j^(r+j).

## failed approaches
- Elementary L2 and L-infinity bounds lose a factor of about X^{1-1/r}, far too weak.
- Circle method needs major arcs beating roughly n^{1/r} and minor-arc cancellation in coupled degree-r Weyl sums with only r+1 variables; not obtained.
- Modular and congruence routes are closed, since local coverage is fine; the obstruction is global.
- Brute-force search up to 1e8 to 4e10 finds no exception at large scale, so it gives no counterexample.

## tractability
2

## attack
1) Reduce to a sparse-set additive problem: find three or four structured families of r-powerful numbers (a^r, a^r*b^(r+1), p^r*q^(r+1)) whose sumset has positive density in every class, then prove coverage by a second-moment/circle method on a ternary form, as Heath-Brown did for r=2. The obstacle is that the density is about X^{(r+1)/r - 1} only for r=2, and for r>=3 the counting exponent per summand drops toward 1/r. 2) Computation: push the exception search for r=3 and r=4 far beyond 1e8, using sieved bitsets with convolution and the explicit parametrization. Look for a large exception that would suggest falsity, or a clean cutoff that would support a conditional or finite-check argument. This only helps if some theorem gives an effective threshold. 3) Unconventional: treat r+1 summands as a Waring-type problem with a^r, b^r, and so on, and mix in one summand from the multiplicative family (a^r*c^(r+1)), whose free coprime parameter c gives a degree-r form with extra variables. Then apply Vaughan-Wooley / efficient-congruencing-style mean-value bounds, or the recent Vinogradov main-conjecture technology, to the restricted-variable Weyl sums. Obstacle: the powerful-number parametrization has non-smooth coprimality and squarefree constraints, so the Weyl sums are not standard. Realistically a full proof is far off; the best prospects are a conditional or partial result, or a counterexample hunt, and the latter is unlikely since computations show exceptions thinning out.
