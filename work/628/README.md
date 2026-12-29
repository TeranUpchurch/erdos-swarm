# Erdős Problem #628 (Erdős–Lovász Tihany & Double-Critical Graph Conjecture)

This directory contains **7 kernel-verified Lean 4 proof files** (zero `sorry`, zero `native_decide`, standard Lean 4 axioms only, verified against pinned `google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`) and **reproducible C++20 exhaustive / all-`n` verification certificates** for Erdős Problem #628, focused on the 58-year-old **`(2, 5)` Double-Critical Graph Conjecture (`k = 6`)** and its general-`k` structure.

## 1. Kernel-Verified Lean 4 Theorems (7/7 Green — GHA Run `52446356607`)

| File | Scope | Main Theorems Proved |
|---|---|---|
| `Erdos628.erdos_628.R1.H1.R1.H1.lean` | `k = 4` (`(2, 3)`) | Complete proof of OMA step `R1.H1.R1.H1` (every `K_4`-free `4`-vertex-critical graph splits `(2, 3)`). |
| `Erdos628_dc_cliqueFree.lean` | **All `k ≥ 4`** | Every non-complete `k`-chromatic double-critical graph is `K_{k-1}`-free (`ω(G) ≤ k - 2`); corollaries for `k = 5` (`K_4`-free, independent common neighborhoods, triangle-free neighborhoods). |
| `Erdos628_k5_delta10.lean` | `k = 5` | General `antiRank` (`V \ N[u]` has an edge ⇒ `G[N(u)]` is `(k-3)`-colorable) and **`δ(G) ≥ 10`** for any non-complete `5`-chromatic double-critical graph (eliminating `M_8` and `Q_3`). |
| `Erdos628_k6_delta8.lean` | **`k = 6` (All `n`)** | **`δ(G) ≥ 8`** for every non-universal vertex `u` in a `6`-chromatic, `6`-vertex-critical, double-critical graph (improving Kawarabayashi–Pedersen–Toft 2010's `δ(G) ≥ 7`). |
| `Erdos628_k6_min_deg_window.lean` | **`k = 6` (All `n`)** | General degree-window theorem: **`δ + 3 ≤ n ∧ δ + (δ + 2) / 3 < n`** (giving `n ≤ 14 ⇒ δ ∈ {8, 9}`, `n = 15 ⇒ δ ∈ {8, 9, 10}`, `n = 16 ⇒ δ ∈ {8, 9, 10, 11}`). |
| `Erdos628_k6_outside_tri.lean` | **All `k ≥ 3`** | Every edge in `B = V \ N[u]` lies in a triangle inside `B`, and **`δ(G[B]) ≥ 2`** at any minimum-degree vertex `u` (collapsing `B_4 → 2`, `B_5: 33 → 6`, `B_6: 155 → 28`). |
| `Erdos628_unique_3col_outside.lean` | **`k = 6` (All `n`)** | Whenever `H = G[N(u)]` is uniquely `3`-colorable (true for both `deg(u) = 8` graphs and `57/67` `deg(u) = 9` graphs) and `δ(G[B]) ≥ 3`: the rainbow outside set `S` is an **independent set**, every `B_i` is **triangle-free**, and every edge in `B_i` has a common neighbor missing `P_i` (forcing the low-attachment set `O` to be **non-empty**, else `G` is `4`-colorable). |

## 2. All-`n` Local-Obstruction Theorems (No Bound on `n`)

Publicly verified on CircleCI (`3b850d0`) and GitHub Actions (`52442126558`):

- **`no_adj_8_8`** (`scripts/erdos628_no_adj_8_8.cpp`): In **any** non-complete `6`-chromatic double-critical graph of **any** order `n`, **no vertex of degree `8` is adjacent to any vertex of degree `8`** (`184` neighborhood gluings, `90,240` bipartite completions → `0` survivors using only `K_5`-free + `4`-colorability).
- **`no_adj_8_9`** (`scripts/erdos628_no_adj_8_9.cpp`): For **all `n ∈ ℕ`**, every neighbor of an `m = 2` degree-`8` vertex has degree `≥ 10`, and `6/8` neighbors of an `m = 1` degree-`8` vertex have degree `≥ 10` (leaving only `12` unique `13`-vertex gadgets at `v ∈ {6, 7}` with `H_9 #63`).
- **Rainbow `4`-coloring & `n ≥ 18` degree-`8` bound** (`scripts/erdos628_k6_rb4_analysis.cpp`): Both `H_8` graphs (`m = 1, 2`) have `max |N_H(b)| = 5` (`δ(B) ≥ 3`), and combined with `no_adj_8_8`, `no_adj_8_9`, and `O ≠ ∅`, **any degree-`8` vertex forces `n ≥ 18`** (eliminating `δ = 8` on `n = 16, 17` with zero search). Of `67` unique `H_9` graphs, `14` are eliminated for all `n` (`0` rainbow `4`-colorings).

## 3. World-Record Order Frontier for `(2, 5)` Double-Critical (`k = 6`)

Previous public record (`erdosproblemaday.com`): **`n ≤ 13`** (`12.37B` graphs). We exhaustively closed **`n = 14`**, **`n = 15`**, and **`n = 16`** (`n_min ≥ 17`):

| Order `n` | Allowed `δ(G)` | Verification Receipt | Result |
|---|---|---|---|
| **`n = 14`** | `{8, 9}` | CircleCI `2b0f0dd` (`dc6-n14-deg8`, `dc6-n14-deg9`) + PySAT Glucose4 CEGAR cross-check | **0 graphs** (closed) |
| **`n = 15`** | `{8, 9, 10}` | CircleCI `77fa499` (`dc6-n15-deg8`, `dc6-n15-deg9`) + CircleCI `3b850d0` / GHA `52442126558` (`deg10`, `0.054s`) | **0 graphs** (closed) |
| **`n = 16`** | `{8, 9, 10, 11}` | `δ = 8` eliminated by all-`n` theorem (`n ≥ 18`); `δ = 9, 10, 11` verified on GHA `52442126558` (`0.19s`, `3.27s`, `0.019s`) | **0 graphs** (closed) |
| **`n = 17`** | `{9, 10}` remain | `δ = 8` eliminated (`n ≥ 18`); `δ = 11` closed (`10.09s`, `scripts/erdos628_dc6_n17_deg11.cpp`); `δ = 12` eliminated analytically (`0.0001s`) | In progress |

## 4. General-`k` Implications
- **`k = 5`**: `δ(G) ≥ 10` (kernel-verified in Lean 4).
- **`k = 6`**: `δ(G) ≥ 8` (kernel-verified in Lean 4), `no_adj_8_8`, `n ≥ 17`.
- **`k = 7`**: At `δ = k + 1 = 8`, only two `4`-partite graphs `K_{2,2,2,2} - M_4` satisfy `strict nns`, and rainbow `5`-coloring eliminates `K_8 - (C_4 ∪ C_4)` — leaving **`K_8 - C_8` as the unique surviving `δ = 8` neighborhood for all `n ∈ ℕ`**.
