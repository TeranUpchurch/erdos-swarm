# Erdős #410 — notes (attempt 1, 2026-12-23)

Claim: for n>=2, a_k = σ_k(n) satisfies a_k^{1/k} -> ∞. Status: open (see prior_art.md). Result of this attempt: **none**.

## Elementary reduction (easy, essentially already in prior_art "open steps" (2); recorded for precision)
- a even => a_{j+1}/a_j >= 3/2.
- a odd and not a square => σ(a) even (σ(a) odd iff a is a square or twice a square).
- So the only way to have two consecutive steps both with ratio < 3/2 is a_j an odd square.
  Orbit decomposes into: maximal chains of odd squares x_0^2 -> x_1^2 -> ... (σ(x_i^2)=x_{i+1}^2),
  then at most one odd non-square, then an even term.
- Hence: exponential growth c^k (already new vs the known polynomial bound) follows from EITHER
  (A) odd-square→odd-square steps have ratio >= c>1 uniformly, OR
  (B) the odd-square states of any orbit have upper density < 1 (e.g. chains σ(x^2)=y^2, σ(y^2)=z^2,... of bounded length).

## Attack 1 (route A) — DEAD
Pell construction: p^2+p+1 = 3 s^2 <=> (2p+1)^2 - 12 s^2 = -3. Solutions (7+2√12 unit) give primes
p = 313, 2288805793, 86136917171761, 23666840016182721134955337 (pell.py).
For two such primes p,q: σ((pq)^2) = 9 (s_p s_q)^2 is an odd square, ratio - 1 ≈ 1/p+1/q
(3.2e-3, 4.4e-10, 1.2e-14). So single odd-square→odd-square steps can have ratio arbitrarily close
to 1 (unconditionally to any finite precision shown; infinitely often given infinitely many prime
Pell values, or use products of many such). Any proof must be multi-step / density-based.

## Attack 2 (route B, computation) — data only
oddsq.py: odd x <= 3·10^6 with σ(x^2) a square: 17 values (9, 38423, 104855, 247863, ..., 2181409).
None continues: σ(y^2) is never a square for these y. So no odd-square σ-chain of length 2 starting
below 3·10^6. Conjecture: no chain of length 2 (or bounded length) exists. This would give exponential
growth. No proof idea: primes of y come from Φ_d(p), d | 2e+1 (so q ≡ 1 mod ℓ or q=ℓ), mod 8 / mod 3
constraints (σ(p^{2e}) ≡ 1+e(p+1) mod 8; ≡ 2e+1 or 1 mod 3) do not contradict a chain.

## Attacks considered and not pushed (cost limited)
- limsup version: not easier (needs the same Cesàro divergence along a subsequence).
- small-prime persistence (3 | a_j positive proportion): needs equidistribution of large primes mod 3
  along a deterministic orbit — same obstacle as prior work.
- R3 skew-product / ergodic reformulation: no invariant-measure handle since orbit is a single
  deterministic integer sequence; no compactness.

## Remark (small primes in chains)
If a fixed odd prime r divides an odd-square state x^2 then the step ratio is >= σ(r^2)/r^2 (13/9 for r=3).
So "bad" steps have x free of all small primes. 3 | σ(p^{2e}) iff p ≡ 1 (3) and 3 | 2e+1; in the Pell
examples 3 | y, so the step *after* a near-1 step is good if it is again an odd square. A proof of route B
might go: near-1 steps force small primes into y, which then force either a large ratio or exit to even.
Not made rigorous: y can avoid 3 when no p ≡ 1 (3) has exponent 2e with 3 | 2e+1.

## Best next idea
Prove "σ(x^2)=y^2 and σ(y^2)=z^2 has no solutions with x odd >1" (or bounded chain length). Even a
density statement (odd squares have density < 1 along each orbit) would give the first exponential
lower bound σ_k(n) >= c^k, a genuine partial result. Look for a 2-adic or quadratic-residue obstruction
propagated through the Φ_d(p) prime structure of y.
