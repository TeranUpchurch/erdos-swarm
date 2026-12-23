# Prior art for Erdős Problem 680

## verdict
open

## evidence
- Ledger report 2026-11-29 (isitsolved.com/journal/2611.00180): says neither part is proved. Exceptions up to X number O_eps(X^(0.57+eps)), or O(X^(1/2)(log X)^3) under RH, so almost all n work. Search to 10^11 finds only n = 1,3,7,13,23,31,113,115. The paper's reviewer accepted it as a partial result only.
- The same report gives a Lean-checked reduction: part 1 would follow from prime gaps near n being below about sqrt(n) for all large n. The report says this is not known even under RH. The 'clock model' prediction that 116 is the last exception is only a heuristic.
- The formal-conjectures entry for 680 has both statements as sorry. PR #2948, which claimed 'formally solved erdos_680.variants.known_result', was closed. I did not open it, so its content is unverified.
- The lefttosolve2/open-math-agents PRs (Erdos680 parts i and ii) are Lean batches from the same swarm ecosystem. Their titles do not show a full solution. I did not open them.
- arXiv 2606.19863 (consecutive integers free of certain prime factors) has nothing on this problem.

## not checked
- The erdosproblems.com page, which is off-limits, so the current status and forum comments are unseen.
- The contents of the GitHub PRs and the vibemathing repo. I judged them only by title.
- The full text of the ledger paper beyond the summary I fetched.
- A systematic arXiv search for prime gaps below sqrt(n) results or for the e^{(1+eps)sqrt k} second part. Standard searches turned up nothing.

## known results
- Erdős observed that Cramér's conjecture implies the version with e^{(1-eps)sqrt k}, so the first part would follow from a conjectural Cramér-type bound.
- Exceptional n number O(X^0.57+eps) unconditionally and O(X^{1/2} log^3 X) under RH, with a computational check to 10^11.
- The full first part follows from a prime-gap bound of about sqrt(n) near n for all large n. That bound is out of reach even under RH.
- The first part is open as a worst-case statement, and the second part (disproof with e^{(1+eps)sqrt k}) shows no progress.

## failed approaches
- Sieve and density methods give only a density-one (almost all n) result. They cannot rule out a sparse set of exceptions.
- Assuming RH gives gaps of size sqrt(n) log n, not the sqrt(n) the reduction needs, so even RH falls just short.
- No formal or informal full proof exists. The closed formal-conjectures PR #2948 did not settle it.

## tractability
1

## attack
The most concrete line is to show that for large n some k has n+k free of all primes up to k²+1. Equivalently, show an interval after n has a number with no small prime factors, which is a rough-number or prime-gap statement. A possible route is to combine Järviniemi-style or Baker-Harman-Pintz gap results with a sieve for numbers in [n, n+sqrt(n)] that have no prime factor below about k². The obstacle is that the required short interval of length about sqrt(n) lies below what unconditional gap results (n^0.525) and RH (sqrt(n) log n) give. A new idea would be needed to remove the log factor, or to exploit the full freedom of choosing k up to k² around sqrt(n).
