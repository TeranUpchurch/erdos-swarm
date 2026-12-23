# Prior art for Erdős Problem 445

## verdict
open

## evidence
- Statement: for every c>1/2 and all large primes p, every interval (n,n+p^c) contains a,b with ab≡1 mod p.
- Ledger page (erdosledger.com/problems/445): status Open, no full-resolution claim recorded. Browning–Haynes (two-interval criterion for exponents above 3/4) is the only accepted source and is partial.
- Yi Yu Zenodo 24721858 (read): the author says it is 'an endpoint obstruction only' and the full problem remains open. It covers relative-density-one primes and windows of size about sqrt(p)(log p)^0.001 around rational centres u/q with small denominator. It is an AI-generated preprint with no Lean formalization or human review. It neither proves nor disproves the problem.
- The other two Yu preprints (24763458, 24763366) have rigidity/obstruction titles and appear to be follow-ups of the same kind. I did not open them.
- The lefttosolve and formal-conjectures 'heilbronn' and 'heath_brown' entries are marked solved. These are variants (Heilbronn and Heath-Brown exponent results, which are partial and sit above 1/2). The ledger lists the Lean-checked scope as 'partial'.
- DTitovAI/erdos-445-logarithmic-windows is a working preprint on inverse pairs in every cyclic interval for almost all primes. This is a partial, almost-all-primes result.

## not checked
- The two other Yu Zenodo records, in full.
- The Titov repo and the allanpaiz and vibemathing repos.
- The Palomar bundle entry PALOMAR-2026-12-15-000040: I did not check which exact statement was proved. The merged formal-conjectures PR 10652 only links Palomar proofs.
- The lefttosolve open-math-agents Erdos445.erdos_445 Lean batch PRs (291245 and others), which might claim the full statement.
- arXiv search for Browning–Haynes and later work, and the exact exponent in the Heilbronn and Heath-Brown variants.
- The plasma-ai claim page.
- Any very recent arXiv papers on Kloosterman-type short-interval results.

## known results
- Browning–Haynes (2012): the statement holds for c>3/4, via incomplete Kloosterman sums and the Weil bound. This is the standard partial result. The Heilbronn and Heath-Brown variants are in the same range, with the lower exponent possibly improved by Heath-Brown-type bounds.
- Weil's bound for incomplete Kloosterman sums is nontrivial only for intervals of length greater than p^(1/2) log p. A short interval of length p^c with c<=3/4 has to find both a and its inverse in the same short interval, so the pair count needs a bilinear/two-interval argument.
- Yu (AI-assisted, unreviewed): at density-one primes no inverse pair lies within about sqrt(p)(log p)^0.001 of u/q with small q. This is only an endpoint obstruction near rational centres, and it does not contradict c>1/2 for fixed c.

## failed approaches
- Direct Weil/Kloosterman: a two-variable count of a,b in (n,n+H) with ab≡1 mod p needs H>p^(3/4) for the main term to beat the error. Below that the error term dominates.
- Heath-Brown-type and bilinear improvements give only modest gains below 3/4. I did not verify exact exponents.
- The rational-centre obstruction shows that the threshold sqrt(p) cannot be pushed to sqrt(p) times a tiny log power near u/q. This suggests the exponent 1/2 is sharp for the exact-exponent form, but it does not settle fixed c>1/2.

## tractability
1

## attack
1) Bilinear/Kloosterman: use Bourgain–Garaev-style bounds or sum-product methods for bilinear sums of Kloosterman fractions, to break the p^(3/4) barrier. A first goal is any exponent below 3/4 that holds for all n. The obstacle is that the Weil bound alone is exhausted at 3/4, so a genuinely new bound on the incomplete bilinear Kloosterman sum is needed, and all n and all large primes are required. Deligne/Kloosterman moment methods (Kowalski–Michel–Sawin) may help. 2) Lattice/geometry of numbers: ab = 1+kp with a,b in a short interval means the point (a,b) lies near the hyperbola xy≡1. Study the lattice {(x,y): x≡t·y... } for each k. The obstacle is that the intervals are of length p^c with ab<(n+p^c)^2, so n large makes k large and one needs uniformity over n. 3) Unconventional: a computational search for a counterexample at p up to about 10^7 or 10^8. For each p compute the largest empty cyclic window of inverse pairs, and compare max-gap against p^(1/2+eps). This tests whether the real threshold exceeds sqrt(p) times a log power. If it does, the statement is false for c near 1/2. The Yu obstruction hints that windows near u/q are the worst case, so focus on n near p·u/q with small q. A near-rational scan like this is cheap. The obstacle is that asymptotics for fixed c>1/2 cannot be disproved by finite search, so it only guides the structure.
