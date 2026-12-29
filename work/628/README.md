# Erdős Problem #628 (Erdős–Lovász Tihany & Double-Critical Graph Conjecture)

This directory contains **18 kernel-verified Lean 4 proof files** (zero `sorry`, zero `native_decide`, standard Lean 4 axioms only, verified against pinned `google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`) and **reproducible C++20 exhaustive / all-`n` verification certificates** for Erdős Problem #628, focused on the **general-`k` / all-`n` structural grand proof** of the open **`k ≥ 6` Double-Critical Graph Conjecture** (`Erdos628.erdos_628.R1.H1.R1.H3`) and **general `(a, b)` Erdős–Lovász Tihany** (`R1.H2`).

## 1. Kernel-Verified Lean 4 Theorems (18/18 Green — CircleCI `253d0b2` / `f9b842d` / `1a47d29` & GHA `52457895126`)

| File | Scope | Main Theorems Proved |
|---|---|---|
| `Erdos628.erdos_628.R1.H1.R1.H1.lean` | `k = 4` (`(2, 3)`) | Complete proof of OMA step `R1.H1.R1.H1` (every `K_4`-free `4`-vertex-critical graph splits `(2, 3)`). |
| `Erdos628_dc_cliqueFree.lean` | **All `k ≥ 4`** | Every non-complete `k`-chromatic double-critical graph is `K_{k-1}`-free (`ω(G) ≤ k - 2`); corollaries for `k = 5`. |
| `Erdos628_min_deg_order_bound.lean` | **All `k ≥ 4`, all `n`** | General `antiRank_of_non_apex` and **`n ≥ δ + ⌈δ / (k - 3)⌉ + 2`** for every non-apex `k`-chromatic double-critical graph (strictly strengthens the `k = 6` bound and immediately rules out `n = 17, δ = 12`). |
| `Erdos628_delta_k_plus_1.lean` | **All `k ≥ 4`, all `n`** | Complete complement classification at `deg(u) = k + 1`: `Δ(H̄) ≤ 2`, **no degree-1 vertices**, **no `C_3`**, **no `C_4`** (forcing every component of `H̄` to be `K_1` or `C_r` with `r ≥ 5` and `∑ ⌊r/2⌋ ≥ 4`, unifying `δ ≥ k + 2` for `k ≤ 6` and `H ≅ K_8 - C_8` uniqueness at `k = 7`), plus **`no_outside_hits_cycle_arc`** (ruling out adjacent degree-`(k+1)` cycle-complement vertices for all `k ≥ 7`). |
| `Erdos628_bipartite_nbr_2k.lean` | **All `k ≥ 4`, all `n`** | **`deg(o) ≥ 2k`** for ANY vertex `o` with a nonempty bipartite neighborhood `G[N(o)]` (simultaneously generalizes `k = 5 ⇒ δ ≥ 10` and forces `deg(o) ≥ 12` for every `o ∈ O` in the `|S| = 2` branch at `k = 6`). |
| `Erdos628_clique_common_nbr.lean` | **All `k ≥ 4`, all `n`** | Unified **clique common-neighborhood theorem**: for any `r`-clique `K` (`1 ≤ r ≤ k - 2`), `⋂_{w ∈ K} N(w)` is `(k - 2 - r)`-colorable (unifying `antiRank`, bipartite edge common neighborhoods at `k = 6`, independent first-layer absorption classes around any `K_{k-2}` in `H1`, and `K_{k-1}`-freeness). |
| `Erdos628_unique_col_outside_general_k.lean` | **All `k ≥ 5`, all `n`** | General-`k` lift of `Erdos628_unique_3col_outside.lean`: whenever `G[N(u)]` is uniquely `(k - 3)`-colorable with `δ(G[B]) ≥ 3` and `|B| ≥ 5`, `S` is an independent set, `B_i` is triangle-free, and **`O ≠ ∅`** (`∃ o ∈ B` missing ≥ 2 color classes of `N(u)`). |
| `Erdos628_max_unique_col.lean` | **All `k ≥ 5`, all `n`** | General-`k` maximal uniquely `(k - 2)`-colorable subgraph decomposition (14 theorems targeting OMA `H1`: `ω(G) = k - 2`): `exists_maximal_unique_col`, **`|S| ∈ {0, 2}`**, full structure of `|S| = 2` (unique outside edge, common neighbor in every color class, no removable vertex touches `O`, removable neighbor of `s₁` is unique neighbor of both `s₁, s₂` in its color class, peeling chain obstruction, isolated triangle exterior `G - H' = {h, s₁, s₂} ⊔ O'`, and **no removable edge touching missed color `c₀`**); and full structure of **`S = ∅`** (`χ(G[O]) ≥ 3` + triangle inside `O` per missed color). |
| `Erdos628_stiebitz_chain_general_k.lean` | **All `k ≥ 4`, all `n`** | Lifts Stiebitz's `k = 5` core engine (`BuiltK`, `exists_terminal_prefix`, **`exists_two_obstructed_extensions`**) to **all `k ≥ 4`**: every `k`-chromatic double-critical graph has a maximal uniquely `(k - 2)`-colorable chain `s`, an edge `xy ∈ s`, and two distinct common neighbors `u ≠ v ∉ s` whose extensions `s ∪ {u}, s ∪ {v}` are both non-uniquely `(k - 2)`-colorable. |
| `Erdos628_tihany_ba_plus_1.lean` | **All `3 ≤ a ≤ b`, all `n`** | Targets OMA `R1.H2.R1.H1`: proves `N(K_a)` is `K_{b - a}`-free, **completely closes `R1.H2.R1.H1` for all `3 ≤ a ≤ b ≤ a + 1`** (`(3,3), (3,4), (4,4), (4,5), ...`), and proves `N(K_a)` is an independent set of size `≥ a + 1` for all `b = a + 2`. |
| `Erdos628_kempe_chains.lean` | **All `k ≥ 4`, all `n`** | General-`k` **Kempe-chain connectivity theorem**: for any edge `ab` and `(k - 2)`-coloring `c` of `G - {a, b}`, if `z_i` is the unique common neighbor of `a, b` of color `i`, then for EVERY color `j ≠ i`, `z_i` lies in the same `(i, j)`-Kempe component as some common neighbor `z_j` of color `j`! |
| `Erdos628_delta_ge_k_plus_1.lean` | **All `k ≥ 4`, all `n`** | Formalizes Kawarabayashi–Pedersen–Toft (2010)'s foundational minimum-degree bound: **`δ(G) ≥ k + 1`** for every non-apex `k`-chromatic double-critical graph! |
| `Erdos628_order_ge_k_add_5.lean` | **All `k ≥ 4`, all `n`** | Chains `δ(G) ≥ k + 1` with `n ≥ δ + ⌈δ / (k - 3)⌉ + 2` to prove **`n ≥ (k + 1) + ⌈(k + 1) / (k - 3)⌉ + 2`** and **`n ≥ k + 5`** for every non-apex `k`-chromatic double-critical graph! |
| `Erdos628_k6_outside_tri.lean` | **All `k ≥ 3`** | Every edge in `B = V \ N[u]` lies in a triangle inside `B`, and **`δ(G[B]) ≥ 2`** at any minimum-degree vertex `u`. |
| `Erdos628_k5_delta10.lean` | `k = 5` | General `antiRank` and **`δ(G) ≥ 10`** for any non-complete `5`-chromatic double-critical graph. |
| `Erdos628_k6_delta8.lean` | **`k = 6`, all `n`** | **`δ(G) ≥ 8`** for every non-universal vertex `u` in a `6`-chromatic, `6`-vertex-critical, double-critical graph (improving Kawarabayashi–Pedersen–Toft 2010's `δ(G) ≥ 7`). |
| `Erdos628_k6_min_deg_window.lean` | **`k = 6`, all `n`** | Degree-window theorem `δ + 3 ≤ n ∧ δ + (δ + 2) / 3 < n`. |
| `Erdos628_unique_3col_outside.lean` | **`k = 6`, all `n`** | Whenever `H = G[N(u)]` is uniquely `3`-colorable (both `H_8` graphs and `57/67` `H_9` graphs) and `δ(G[B]) ≥ 3`: `S` is an **independent set**, every `B_i` is **triangle-free**, every edge in `B_i` has a common neighbor missing `P_i`, and **`O_nonempty_of_unique_3col`** (`O ≠ ∅` whenever `|B| ≥ 5`, else `G` is `4`-colorable). |

## 2. All-`n` Local-Obstruction Certificates (No Bound on `n`)

Publicly verified on CircleCI (`3b850d0`) and GitHub Actions (`52442126558`):

- **`no_adj_8_8`** (`scripts/erdos628_no_adj_8_8.cpp`): For **all `n ∈ ℕ`**, no degree-`8` vertex is adjacent to any degree-`8` vertex (`184` gluings, `90,240` completions → `0` survivors).
- **`no_adj_8_9`** (`scripts/erdos628_no_adj_8_9.cpp`): For **all `n ∈ ℕ`**, every neighbor of an `m = 2` degree-`8` vertex has degree `≥ 10`, and `6/8` neighbors of an `m = 1` degree-`8` vertex have degree `≥ 10` (`12` unique `13`-vertex gadgets remain at `v ∈ {6, 7}` with `H_9 #63`).
- **Rainbow `4`-coloring & `n ≥ 18` degree-`8` bound** (`scripts/erdos628_k6_rb4_analysis.cpp`): Any degree-`8` vertex forces **`n ≥ 18`**; `14/67` `H_9` graphs have `0` rainbow `4`-colorings (dead for all `n`).

## 3. World-Record Order Frontier for `(2, 5)` Double-Critical (`k = 6`)

Previous public record (`erdosproblemaday.com`): **`n ≤ 13`**. We exhaustively closed **`n = 14`**, **`n = 15`**, and **`n = 16`** (**`n_min ≥ 17`**):

| Order `n` | Allowed `δ(G)` | Verification Receipt | Result |
|---|---|---|---|
| **`n = 14`** | `{8, 9}` | CircleCI `2b0f0dd` (`dc6-n14-deg8`, `dc6-n14-deg9`) + PySAT cross-check | **0 graphs** (closed) |
| **`n = 15`** | `{8, 9, 10}` | CircleCI `77fa499` + CircleCI `3b850d0` / GHA `52442126558` | **0 graphs** (closed) |
| **`n = 16`** | `{8, 9, 10, 11}` | `δ = 8` (`n ≥ 18`); `δ = 9, 10, 11` verified on GHA `52442126558` (`0.19s`, `3.27s`, `0.019s`) | **0 graphs** (closed) |
| **`n = 17`** | `{9, 10}` remain | `δ = 8` (`n ≥ 18`); `δ = 11` closed (`10.09s`); `δ = 12` eliminated by `Erdos628_min_deg_order_bound.lean` | Deprioritized for all-`n` grand proof |
