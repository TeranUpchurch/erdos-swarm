# Erdős 1113: notes from attempt 1 (2026-12-23)

Result: **none**. The problem is still open. Below are reductions that are correct but standard. They explain why every route ends at a Fermat-number-type obstruction.

## 1. Profinite / compactness criterion (correct, elementary)
The prime 2 divides 2^k m+1 only for k=0, so it can be ignored for k>=1. For an odd prime p not dividing m, the set {k : p | 2^k m+1} is either empty or one class k ≡ k_p (mod ord_p 2). This set is clopen in Ẑ.
**Lemma.** m has a finite covering set ⇔ these clopen classes, taken over all odd primes p, cover Ẑ. (Use compactness, and note that a finite cover of all k>=1 is periodic.)
So proving "no finite cover" means finding κ ∈ Ẑ that lies in no class: for every odd p ∤ m, 2^κ m ≢ -1 (mod p), where 2^κ is read inside <2> mod p.

## 2. Integer κ only works for m = 2^e − 1 (correct)
- If κ = -n with n>=0, then p | 2^κ m+1 ⇔ p | m+2^n. So κ is uncovered ⇔ m+2^n is a power of 2. For odd m this forces n=0 and m = 2^e − 1.
- **Lemma.** If m = 2^e−1 is Sierpinski, it has no finite cover. Proof: let L = lcm of ord_p(2) over the odd p in P. Then 2^L m+1 ≡ m+1 = 2^e (mod p), so no p in P divides it.
- So a Sierpinski number of the form 2^e−1 would give a YES answer. But m x^t+1 is irreducible (Capelli), and 2^e−1 is never a perfect power. There is therefore no algebraic reason for the values at k ≡ 0 (mod huge L) to be composite, and heuristically no such m is Sierpinski.
- Computation (sieve_mersenne_m.py): for e = 33, 97, 125, 129, 145, 153, 177, 193 there is no prime 2^k(2^e−1)+1 with k <= 3000. The k that survive sieving by primes < 1e5 are highly 2-divisible (they lie close to κ=0, as predicted). This is only curiosity, not a route: proving that infinitely many of these values are composite is hopeless.

## 3. Non-integer κ: the obstruction is a q-adic sieve against primitive divisors
Fix all ℓ-components of κ (ℓ ≠ q) to rational values and leave κ_q ∈ Z_q free. Then a prime p can only matter if ord_p(z) is a power of q, for some fixed z built from m and 2. If κ is not an integer, z ≠ ±1 and z is not a pure power of 2 (because m is odd and >1). The relevant primes are then the primitive divisors of z^{q^j} − 1 for all j. Each one rules out one class of κ_q mod q^{j−O(1)}.
- Worked case: m = a^4 (the FFK/Izotov example), κ ≡ 2 mod 4, odd components 0. Here p ≡ 3 (mod 4) never matters. The relevant p are the primitive divisors of a^{2^j}+1 with v_2(ord_p 2) = j. Each rules out one class of u (where κ_2 = 2u) mod 2^{j−1}.
- The rigorous measure bound needs Σ_j N_j 2^{-j} < 1, where N_j is the number of such prime factors. The trivial bound N_j <= 2^j log2(a)/(j+1) gives a **harmonically divergent** sum. Any proof therefore needs ω(Φ_{q^j}(z)) = O(q^j / j^{1+ε}), a Fermat-number-type statement that is far out of reach. This is the same reason a NO answer would imply infinitely many Fermat primes.
- A "global" choice (2^κ equal to a global algebraic number in every Sylow part) collapses to the integer case, by Schinzel-type local-global results for membership in <2>.

## Dead ends (do not repeat)
- Union bound / Haar measure over all p: Σ_p 1/ord_p(2) diverges, because Zsigmondy gives at least one prime per order d.
- Covering-system theorems (Hough, BBMST) need bounded multiplicity of moduli. Here the multiplicity is up to ~d/log d and is not controlled.
- The m = 2^e−1 route needs a Bunyakovsky-violating miracle.

## Best next idea (if anyone continues)
Look for a design (m, q, rational components of κ) where the primitive divisors of z^{q^j}−1 that matter must also satisfy an extra congruence that is rare *provably*. One example would be forcing p ≡ 1 mod q^{2j}, so the trivial bound gains a factor of q^j. Combining Aurifeuillian structure in Z[i] or Z[ζ] with the condition v_q(ord_p 2) = j might do this. I did not find such a design.
