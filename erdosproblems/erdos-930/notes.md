# Notes on Erdős 930 (attempt 1, 2026-12-23)

Result: none. The budget was small, so this was a short attempt.

## Computation (search.py: r=2, exponent-vector-mod-l signatures, hashing)
Usage: `python search.py N l kmin kmax`. It finds pairs of disjoint blocks with lengths in [kmin,kmax] (unequal lengths allowed) and endpoints ≤ N whose product is an l-th power.
- Cubes, lengths 2..5, N=2e5: solutions with length 2, e.g. 11·12·242·243 and 539·540·3024·3025. There is a **cube with lengths 3 and 4**: 48·49·50·7·8·9·10 = 840^3. So for r=2 and l=3 we need k ≥ 4. (6..10 with 49,50 is also a cube, lengths 5 and 2.)
- Cubes, lengths 4..6, N=6e5: none.
- Fifth powers, lengths 2..4, N=2e5: none.
- Prior art: squares with r=2, lengths ≥5, up to 8e6: none.

## Theory tried (none of it finished)
1. Top-block reduction: let E be the end of the second-highest block and L the maximum length. Every prime p > max(E,L) that divides an element m of the top block must have l | v_p(m). So every element of the top block is a max(E,L)-smooth number times an l-th power. When the top block lies far above E, this is an Erdős–Selfridge-type setting, but the smooth bound E can be much larger than k. The Erdős–Selfridge product counting then fails, because primes in (L,E] can carry arbitrary exponents. An abc argument on consecutive m, m+1 in the block needs rad(smooth part) small, but prod_{p≤E} p ~ e^E is huge. Dead as it stands.
2. l > r: a prime p > L hits at most r elements, so some element has p^2 | m. Koch already uses this ("exponents > r excluded"). Not new.
3. Heuristic: r blocks of length k up to X give X^r tuples, and the l-free parts have size about X^{ck}. So we expect finitely many solutions once k ≫ r, which supports k growing linearly in r. Proving it seems to need Lang/Vojta-type input (integral points on varieties of general type), or abc plus a new idea for handling shared primes between blocks.

## Best next ideas
- Prove the conditional statement "abc ⇒ conjecture for r=2" first. The case where the blocks are far apart (N ≥ n^C) may be within reach of attack 1 combined with Koch's bound log L ≪ (log N)^{2/3}.
- Read Koch's full preprint and Skałba 2003/2019 (not done; no network).
