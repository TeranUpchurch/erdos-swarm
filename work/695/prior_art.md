# Prior art for Erdős Problem 695

## verdict
unsure

## evidence
- Yi Yu's Zenodo note (records/25064433, Dec 2026) proves m(k) >= c*2^k*5400^{log* k}, where m(k) is the least possible p_k. It says explicitly that neither question of #695 is answered. The lower bound is exponential with base 2, so it does not give p_k^{1/k} -> infinity.
- Yu's companion note (records/25014744) gives exact m(k) for k<=20 (matching OEIS A082449) and 1.536e13 < m(21) <= 64750853277599. These are computations only.
- A mirror of the erdosproblems.com page (primereboot.pages.dev/erdos/problem/695) is labelled SOLVED. It gives no solver, proof, or yes/no answer, and its progress section lists only known partial results. A search snippet mentioned a 'SOLVED (LEAN)' tag, which I could not trace to a source.
- Other pages show the problem as open. google-deepmind formal-conjectures has erdos_695 and erdos_695.variants.upperBound ending in sorry. The therefore.academy page says open with no proof artifact. The lean4human repo and the vibemathing repo are templates or candidate-only, with no result.
- The lefttosolve2/open-math-agents PRs for Erdos695 (R1, R2, variants.upperBound.R1/R2/R2.H2) are merged, and several are still open. Their bodies only say 'Checked locally with tools/check.sh'. They show no statement or argument, so I can't tell whether they settle either question or only a weaker variant.
- A dependency-free proof of the first question, that lim p_k^{1/k} = infinity, would need a good lower bound on prime chains. The known bound is H(p) <= (1+o(1)) log log p / log 2 (Ford-Konyagin-Luca, 'Prime chains and Pratt trees', arXiv:0904.0473), and I could only confirm that paper by title and abstract summary. I could not confirm that it implies the limit statement.

## not checked
- The bodies and Lean files of the lefttosolve2/open-math-agents PRs, especially the merged variants.upperBound ones. Whether they prove the actual second question or only a trivial or conditional variant is unknown.
- Whether the 'SOLVED (LEAN)' tag on erdosproblems.com is real, and what it covers. I may not open that site.
- The full text of Ford-Konyagin-Luca (arXiv:0904.0473) and of the Erdős-Granville-Pomerance-Spiro (1990) and Erdős 1979 papers. I did not read them for a direct statement about p_k^{1/k}.
- The full text of the Yu PDFs, the repo backlands420/erdos-695-prime-chain-minima, and the arXiv listings from the last few weeks.

## known results
- Greedy chain from 2: Linnik's theorem gives p_k <= exp(exp(O(k))).
- Conditional: if every prime p has a prime p' <= p(log p)^{O(1)} with p' ≡ 1 mod p, then p_k <= exp(k(log k)^{1+o(1)}) is achievable. That would settle the second question as 'yes'.
- Every chain has p_k >= 2^k trivially, since each term at least doubles. Yu improves this to c*2^k*5400^{log* k}.
- Ford-Konyagin-Luca give the first nontrivial upper bounds on the longest chain length H(p) ending at p, for almost all p. They settle an Erdős-Granville-Pomerance-Spiro conjecture.
- Exact least terminal primes m(k) are known for k<=20, with bounds on m(21).

## failed approaches
- Nothing documented as failed. The lower-bound side is stuck at exponential growth, and Yu's extra factor 5400^{log* k} is a tiny gain over 2^k. The second question depends on Linnik-type results for small primes p' ≡ 1 mod p. Unconditional Linnik exponents are far too weak, and the needed bound is a polylog, which is beyond GRH-type tools for a single modulus p.

## tractability
2

## attack
["Second question via averaging. The chain does not have to be greedy, so it can use the least prime ≡ 1 mod p only on average. Build a tree of candidates. Use Bombieri-Vinogradov or Barban-Vehov-type results for moduli q in a dyadic range to show that most primes q in [Q,2Q] have a prime ≡ 1 mod q below q(log q)^C, or at least below q^{1+o(1)}. Then pick a chain that avoids the bad q. Obstacle: BV needs moduli up to x^{1/2}, but here the modulus is nearly as large as the prime. This regime is the Linnik-type range, where only Fouvry-Iwaniec / Baker-Harman-type exponents work. Getting p' = q^{1+o(1)} per step is the real gap. The target k(log k)^{1+o(1)} in the exponent only needs average step ratio (log k)^{1+o(1)} in the log, so a weaker 'p' <= p^{1+o(1)} for most p' might be enough if the chain stays in the good set.", "First question via sieve-theoretic structure of Pratt trees. Use the Ford-Konyagin-Luca machinery. A chain of length k ending at p forces p ≡ 1 mod p_{k-1}, with p_{k-1} ≡ 1 mod p_{k-2}, and so on. Show the count of such p up to x is small when k is large relative to log log x. Then prove that p_k^{1/k} bounded would force an impossibly dense set of chains. Obstacle: FKL only works for almost all p, and the limit statement needs every chain, including thin exceptional ones.", "Computational and unconventional line. Extend Yu's exact values of m(k) to k=21..25 with a sieve/DP over chains (the data are in the Zenodo notes and the backlands420 repo). Fit m(k)^{1/k}. If it keeps growing, this gives evidence for 'yes' and shows which multiplier patterns, such as 2,4,6,8, dominate. Then try to prove a recursion m(k+1) >= (1+delta_k) * 2 * m(k), where delta_k grows with k, and the multiplier pattern gives the obstruction. An unconventional idea is to treat the chains as a graph and use an LP or SAT/ILP certificate that, for each k, the multiplier sequences with small product are infeasible modulo small primes. The aim is to find a general finite obstruction that produces any unbounded growth in p_k^{1/k}."]
