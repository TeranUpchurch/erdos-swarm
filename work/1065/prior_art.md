# Prior art for Erdős Problem 1065

## verdict
unsure

## evidence
- Statement: infinitely many primes p=2^k q+1 (q prime, k>=0); or p=2^k 3^l q+1. k=0 allows p=q+1, so k>=1 is the real content (k=1 gives safe primes, which is Sophie Germain-hard).
- Ledger lead: Zenodo 24762701, Adam Henriksson, 'Sophie Germain primes from the Erdős–Selfridge growth bound' (2026-12-02, unreviewed preprint). Ledger summary says it is CONDITIONAL on infinitely many Erdős–Lacampagne–Selfridge exceptions plus other hypotheses (finitely many second-kind prime starts, eventual log g(k) >> k/log k). Does not settle the statement unconditionally. I could not read the PDF; only the Zenodo landing page and the ledger summary.
- GitHub lefttosolve2/open-math-agents PRs (many, 'Erdos1065.erdos_1065.parts.i/ii'): batches of AI-generated Lean/step files, some merged, some closed. Titles only; I did not open them. No evidence of a verified full resolution.
- vibemathing repo for #1065: README says candidate-only, no result claimed, closure needs independent verification.
- Web search: formal-conjectures (DeepMind) lists both parts as unsolved; OEIS A074781 notes the question is open. Guy B46.

## not checked
- Contents of the Henriksson PDF (binary, unreadable via fetch; saved locally in tool-results) - need to confirm it is conditional
- Content of the lefttosolve2 PRs (e.g. #314292, #292436) - whether any claims a full proof
- arXiv listing search for 2026 papers on p=2^k q+1 beyond one general search
- Erdős problems forum thread (site not opened per rules)
- Literature on Pratt-tree/p-1 shape results (Pomerance, Ford, Luca, Shparlinski) for part ii specifics

## known results
- Pratt tree/Pomerance-type heuristics: expected true, with density ~ x/log^2 x for each fixed k.
- Part (i) with k=1 is infinitely many safe primes, which is open (implied by Dickson/Schinzel-type conjectures).
- Unconditional: Chen-type results give p=2q+1-like with q a P2 almost prime, not prime. Sieve methods with the Bombieri-Vinogradov range give infinitely many primes p with p-1 = 2^k * m for m with few prime factors, but not m prime.
- Part (ii) with 2^k 3^l has an additional degree of freedom (varying k,l), which looks like a strict 'S-unit times prime' shift question, still open.

## failed approaches
- Plain sieve methods have the parity barrier: they cannot force q prime.
- Henriksson's route needs unproven hypotheses on Erdős-Lacampagne-Selfridge exceptions, so is conditional.
- AI/Lean batch efforts show no sign of a closed proof; part ii attempts were closed.

## tractability
1

## attack
1) Let k vary: p-1 = 2^k q with k unbounded, so Fermat-type numbers or Proth-like forms may avoid the sieve parity barrier. Use a Bombieri-Friedlander-Iwaniec style bilinear argument over the family of p in {2^k q+1}. Obstacle: the count is only x/log^2 x and level-of-distribution results cannot detect primes in the sparse set. 2) Part (ii): use Baker-type/Stewart S-unit methods on the largest prime factor of p-1 with the shape P+(p-1) = (p-1)/(2^k 3^l). Needs p-1 to be 3-smooth times a prime, so (p-1)/P+(p-1) 3-smooth; known results on Pratt trees with missing primes (arXiv 1212.3498) give sparse thin-set sieving, so check whether these give infinitely many p with (p-1)/gpf(p-1) being {2,3}-smooth. Obstacle: they give almost-prime-type structure, not exact primality. 3) Unconventional: a computational search for structure, e.g. the Henriksson hypotheses (ELS exceptions) are testable heuristically. Also check whether his conditional chain could be unconditional by a Sophie-Germain-free argument; or dualize and show a counterexample to the claimed hypotheses is impossible. Realistically low odds."]
