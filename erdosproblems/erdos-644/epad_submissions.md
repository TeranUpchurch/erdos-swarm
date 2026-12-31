# Submissions on erdosproblemaday.com/problem/644 (read 2026-12-23)

These verdicts come from that site's AI referees. Only one is formally checked (Lean).

| Date | Author | Claim | Site verdict |
|---|---|---|---|
| 12-12 | Jonathan Agustin | The Fon-Der-Flaass–Kostochka–Woodall parity family has (7,2) for every m >= 3: for seven 4m-subsets of a (7m+1)-set with no 2-transversal, one is the symmetric difference of two others. Uses a weight argument on intersecting "missing-index" triples and Fano parity. doi:10.5281/zenodo.25128486 | VERIFIED |
| 12-16 | Carlos Ibáñez Sánchez | f(12,7) = 10, proved in Lean. github.com/Ovidio1988/Erdos-644-Transversals (PROOF.md: 79 rows, 71 forbidden profiles) | VERIFIED (Lean) |
| 12-20/21 | Víctor Gómez | f(4,7) = 3 by exhaustive search; the lower bound is K_6^(4). github.com/machbel/erdos-644-f47 | VERIFIED (computer) |
| 12-21 | Fernando Moreno Ruiz | f(k,7) <= ceil(21k/25)+1, a 1000-line query/reply proof (seven.pdf), **and f(k,8) <= ceil(4k/5) for k >= 2 (eight.pdf)**. github.com/f3rnandomoreno/erdos-644-transversal-bounds, commit c32f555 | UNVERIFIED |
| 12-21 | Moreno | Energy result: k <= 4m and tau > 3m give expected intersection > (1+1/3600)m and tau* < 3600k/(3601m) (energy.pdf, 6a2b1a2) | UNVERIFIED |
| 12-21 | Moreno | Window theorem for r = 7, k = 4m, m >= 1.3e6: if no two edges meet in (11m/6, 3m], then tau <= 3m+1 (structure.pdf, 1a40a4c). That is the window (0.458k, 0.75k]. | UNVERIFIED |
| 12-22 | Moreno | For families on n <= 15k/8 points with P_7: tau <= ceil(787k/1000)+3 (addenda/narrow.pdf, 8a769f7) | VERIFIED |
| 12-22 | Moreno | Anchored almost-core theorem under P_7: tau <= k(4z-1)/8 + 9/8, and the +9/8 is attained (cores/cores.pdf, f68ffe4) | VERIFIED |

The site's own report (Jul 2026) gives 10 <= f(12,7) <= 11, since settled at 10 by Ibáñez.

## Relevance to our r = 9 work

- **Nobody has posted r = 9 work.** Our Theorems C, D and F and the certified nu_8 and nu_9 values look unclaimed here.
- **Moreno's eight.pdf, f(k,8) <= 4k/5,** is the only upper bound for r = 8. Our lower bound is 5k/7, so his query/reply method is the closest relative of our row/Hall method. Read eight.tex before trying r = 8.
- **Moreno's structure.pdf is the r = 7 version of our Theorem D/F window**, and it needs an entropy argument. His Lemma 2 (three-query transfer) may give the transitivity step that Theorem F needs at 5/9.
