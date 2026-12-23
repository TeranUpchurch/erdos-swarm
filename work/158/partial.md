# Erdős 158: an improved constant ceiling (partial result)

**The question is not settled here.** It asks whether the liminf is 0. This note only lowers an upper bound for it.

## Theorem
Let g >= 1 and let A ⊂ {1,2,...} be infinite, such that every n has at most g representations
n = a+b with a <= b, a,b ∈ A. Then

    liminf_{N→∞} |A∩[1,N]| / √N  <=  2 √((2g-1)/π).

For g = 2 (Problem 158) the bound is √(12/π) = 1.9544...
The direct pair count gives √(8g/π), which is 4/√π = 2.2567... for g = 2.

## Proof
Let f(z) = Σ_{a∈A} z^a for |z|<1, and f(z)² = Σ_n r(n) z^n, where r(n) counts ordered
representations. So r(n) is an integer with 0 <= r(n) <= 2g.

Fix 0<ρ<1 and put q = 1-ρ², F = f(ρ²) > 0, U = qF². Then

    Σ_n r(n) ρ^{2n} = F² = U/q,    Σ_{n>=0} ρ^{2n} = 1/q.                       (1)

Since r(n) >= 0, the bound r(n) <= 2g gives 0 < U <= 2g. Let h(z) = f(z)² - U/(1-z) = Σ_{n>=0} (r(n)-U) z^n.
By Parseval, r(n)² <= 2g r(n), and (1),

    (1/2π)∫_0^{2π} |h(ρe^{iθ})|² dθ = Σ (r(n)-U)² ρ^{2n} <= 2gU/q - 2U²/q + U²/q = (2gU-U²)/q.

Parseval for f gives (1/2π)∫|f(ρe^{iθ})|² dθ = Σ_{a∈A} ρ^{2a} = F = √(U/q). Now
|f|² = |f²| <= U/|1-z| + |h|. Applying Cauchy-Schwarz to h,

    √(U/q) <= U·I(ρ) + √((2gU-U²)/q),   I(ρ) = (1/2π)∫_0^{2π} dθ/|1-ρe^{iθ}|.   (2)

As ρ→1, I(ρ) = O(log(2/q)). To see this, for |θ|<=π and ρ>=1/2 we have
|1-ρe^{iθ}|² = (1-ρ)²+4ρ sin²(θ/2) >= max((1-ρ)², 2θ²/π²). Integrate the resulting bound over
|θ|<=1-ρ and over the remainder.

Multiply (2) by √q. Since U <= 2g,

    √U <= √(2gU-U²) + o(1)   as ρ→1.                                            (3)

Let U* = limsup_{ρ→1} U. Passing to the limit along a sequence, U* <= 2gU* - U*².
So U* = 0 or U* <= 2g-1, and in both cases U* <= 2g-1.

Let c be the liminf in the theorem. It is finite by the pair count. If c = 0 there is nothing to prove.
Otherwise let 0<c'<c. Then A(x) := |A∩[1,x]| >= c'√x for all real x >= x0. This passes from
integers to reals after lowering c' slightly. With ρ² = e^{-t}, t→0+, partial summation gives

    F = Σ_{a∈A} e^{-ta} = t∫_0^∞ A(x)e^{-tx}dx >= c' t∫_0^∞ √x e^{-tx}dx - c' t x0^{3/2}
      = c'(√π/2) t^{-1/2} - O(t).

Since q = 1-e^{-t} ~ t, U = qF² satisfies liminf U >= c'²π/4. Hence c'²π/4 <= U* <= 2g-1.
Let c'→c to get c <= 2√((2g-1)/π). ∎

## What remains
Everything needed to go from 1.954 to 0. The argument uses only r <= 2g and the second moment.
Even for g = 1, where the liminf is known to be 0, it gives only 2/√π. So it cannot reach 0 by itself.

## Novelty and context
The only prior ceiling recorded in `prior_art.md` is √(8g/π) (claimed, unreviewed). I had no network access,
so novelty is judged against that file only. The technique is standard: an Erdős-Fuchs type
L¹/L² comparison. It improves the squared constant by the factor (2g-1)/(2g).

`check.py` tests (2) numerically on finite sets. The proof does not depend on it.
