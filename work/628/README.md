# Erdős Problem #628 (Erdős–Lovász Tihany & Double-Critical Graph Conjecture)

This directory contains **40 kernel-verified Lean 4 proof files** (zero `sorry`, zero `native_decide`, standard Lean 4 axioms only, verified against pinned `google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`) and **reproducible C++20 exhaustive / all-`n` verification certificates** for Erdős Problem #628, focused on the **general-`k` / all-`n` structural grand proof** of the open **`k ≥ 6` Double-Critical Graph Conjecture** (`Erdos628.erdos_628.R1.H1.R1.H3`) and **general `(a, b)` Erdős–Lovász Tihany** (`R1.H2`).

## Highlights
- **Complete, Unconditional Lean 4 Proofs of `(3, 3)` (Brown–Jung 1969) & `(3, 4)` (Mozhan / Stiebitz 1987) for ALL `n ∈ ℕ`:** `Erdos628_tihany_3_3_and_3_4_complete.lean` (`erdos_lovasz_tihany_3_3` and `erdos_lovasz_tihany_3_4`), verified on CircleCI (`3368637`).
- **Complete `K_3`-free Proof for ALL `(3, b)` (`b ≥ 3`, all `n ∈ ℕ`):** `Erdos628_tihany_3_b_triangle_free.lean` — closing `ω(G) ∈ {2, 3, b, b + 1}` simultaneously for every `(3, b)` (`b ≥ 3`) and closing 4 of 5 clique numbers for `(3, 5)` (leaving only `ω = 4`, where `Erdos628_tihany_omega_ap1_flower.lean` proves `n ≥ 16` and the 4-petal flower decomposition).
- **General `(a, b)` (`a, b ≥ 2`, all `n ∈ ℕ`) Tihany Toolkit:** `ω(G) ∈ {a, b}` closed (`Erdos628_tihany_general_ab_omega_a_b.lean`), local maximal-clique extension (`every_Ka_extends_to_Kap1`, `every_Kb_extends_to_Kbp1`), `|N(K_a)| ≥ b - 1` + Kempe-chain connectivity (`Erdos628_tihany_clique_common_nbr_kempe.lean`), Dirac's `k`-critical reduction & clique-cutset theorem (`Erdos628_critical_reduction.lean`, `Erdos628_critical_no_clique_cutset.lean`), and `sub_tihany_split` for all `a + b ≤ k`.
- **General-`k` (`k ≥ 4`, all `n ∈ ℕ`) Double-Critical Grand-Proof Library:** `ω(G) ≤ k - 2`, `δ(G) ≥ k + 1`, `n ≥ δ + ⌈δ/(k-3)⌉ + 2 ≥ k + 5`, `κ(G) ≥ 3` & `|T| ≥ ω(T) + 2` unconditionally, `δ(G[B(u)]) ≥ 2`, `k`-edge-criticality & color-class lift, tight-edge Kempe-chain bijection, `(r - 1)·deg(o) ≥ r·(k - 1)` for `r`-colorable neighborhoods, `α(G) ≥ 3` for `k ≤ 6`, `ω = k - 2` complement diamond structure (`Erdos628_dc_max_clique_complement.lean`), maximal uniquely `(k - 2)`-colorable decomposition (`|S| ∈ {0, 2}`, 14 theorems), and general-`k` Stiebitz chain.

## 1. Kernel-Verified Lean 4 Theorems (40/40 Green — CircleCI & Local Lean 4 v4.33.1)

### A. Complete Tihany Theorems & General-`(a, b)` (`R1.H2`)
| File | Scope | Main Theorems Proved |
|---|---|---|
| `Erdos628_tihany_3_3_and_3_4_complete.lean` | **`(3, 3)` & `(3, 4)`, all `n`** | **COMPLETE unconditional proofs** of `erdos_lovasz_tihany_3_3` (Brown–Jung 1969) and `erdos_lovasz_tihany_3_4` (Mozhan / Stiebitz 1987). |
| `Erdos628_tihany_3_b_triangle_free.lean` | **All `(3, b)`, `b ≥ 3`, all `n`** | Complete `K_3`-free (`ω ≤ 2`) Tihany split for ALL `b ≥ 3` via shortest closed odd walks. |
| `Erdos628_tihany_3_3_triangle_free.lean` | `(3, 3)`, all `n` | Standalone `K_3`-free `5`-chromatic `(3, 3)` split proof. |
| `Erdos628_tihany_3_b_clique.lean` | **All `(3, b)`, `b ≥ 3`, all `n`** | Closes the entire top-clique case `ω(G) = b + 1` for ALL `b ≥ 3`. |
| `Erdos628_tihany_3_b_diamond.lean` | **All `(3, b)`, `b ≥ 3`, all `n`** | Closes `K_{b+1}^-` (diamond) for ALL `b ≥ 3`. |
| `Erdos628_tihany_3_b_Kb.lean` | **All `(3, b)`, `b ≥ 2`, all `n`** | Closes `ω(G) = b` (`K_{b+1}`-free with a `K_b`) for ALL `b ≥ 2`. |
| `Erdos628_tihany_general_ab_omega_a_b.lean` | **All `a, b ≥ 2`, all `n`** | Closes BOTH `ω(G) = a` AND `ω(G) = b` simultaneously for ALL `a, b ≥ 2`. |
| `Erdos628_tihany_top_clique_general_ab.lean` | **All `a, b ≥ 2`, all `n`** | Near-complete outside vertices around a `K_{a+b-2}` form an independent set all missing the same vertex (else disjoint `K_a, K_b`). |
| `Erdos628_tihany_maximal_clique_obstruction.lean` | **All `a, b ≥ 2`, all `n`** | Every `K_a` extends to `K_{a+1}`, every `K_b` extends to `K_{b+1}`, and `G - (T ∪ S_T)` is not `(b - 2)`-colorable. |
| `Erdos628_tihany_clique_common_nbr_kempe.lean` | **All `a, b ≥ 2`, all `n`** | Every color appears on `N(K_a)` in every `(b - 1)`-coloring of `G - K_a`, **`|N(K_a)| ≥ b - 1`**, `|N(K_b)| ≥ a - 1`, and Kempe-chain connectivity on `N(K_a)`. |
| `Erdos628_tihany_omega_ap1_flower.lean` | **All `a ≥ 2, b ≥ 3`, all `n`** | `(a + 1)`-petal flower decomposition at `ω = a + 1` (pairwise disjoint independent petals of size `≥ b - 2`) and **`n ≥ (a + 1)·(b - 1)`** (`n ≥ 16` for `(3, 5)` at `ω = 4`). |
| `Erdos628_tihany_ba_plus_1.lean` | **All `3 ≤ a ≤ b`, all `n`** | Closes OMA `R1.H2.R1.H1` for all `3 ≤ a ≤ b ≤ a + 1` and proves `N(K_a)` is `K_{b-a}`-free. |
| `Erdos628_tihany_subcritical_split.lean` | **All `a + b ≤ k`, all `n`** | `sub_tihany_split` for all `a + b ≤ k` (including `six_chromatic_splits_3_3`). |
| `Erdos628_tihany_chromatic_partition.lean` | **All `k ≥ 2`, all `n`** | Color-class subset chromaticity, universal critical Kempe-chain connectivity, and `{v} ∪ V_I` chromaticity. |
| `Erdos628_critical_reduction.lean` | **All `k ≥ 2`, all `n`** | `exists_k_critical_subset`, `δ(H) ≥ k - 1`, `no_dominated_vertex`, and `tihany_reduces_to_critical`. |
| `Erdos628_critical_no_clique_cutset.lean` | **All `k ≥ 2`, all `n`** | Dirac (1951): no clique cutsets, `2`-connectivity, and independent `2`-cuts for all `k`-critical graphs. |

### B. General-`k` Double-Critical Grand-Proof Library (`R1.H1.R1.H3`)
| File | Scope | Main Theorems Proved |
|---|---|---|
| `Erdos628.erdos_628.R1.H1.R1.H1.lean` | `k = 4` (`(2, 3)`) | Complete proof of OMA step `R1.H1.R1.H1`. |
| `Erdos628_dc_cliqueFree.lean` | **All `k ≥ 4`** | Every non-complete `k`-chromatic double-critical graph is `K_{k-1}`-free (`ω(G) ≤ k - 2`). |
| `Erdos628_delta_ge_k_plus_1.lean` | **All `k ≥ 4`, all `n`** | Kawarabayashi–Pedersen–Toft (2010): **`δ(G) ≥ k + 1`** for every non-apex double-critical graph. |
| `Erdos628_min_deg_order_bound.lean` | **All `k ≥ 4`, all `n`** | `antiRank_of_non_apex` and **`n ≥ δ + ⌈δ / (k - 3)⌉ + 2`**. |
| `Erdos628_order_ge_k_add_5.lean` | **All `k ≥ 4`, all `n`** | **`n ≥ (k + 1) + ⌈(k + 1) / (k - 3)⌉ + 2`** and **`n ≥ k + 5`** unconditionally. |
| `Erdos628_cutset_structure.lean` | **All `k ≥ 2`, all `n`** | Every vertex cut separating edge-containing sides satisfies **`|T| ≥ ω(T) + 2`** (`3`-connected, independent `3`-cuts). |
| `Erdos628_unconditional_connectivity.lean` | **All `k ≥ 3`, all `n`** | `no_dominated_vertex`, `outside_every_vertex_in_triangle` (`δ(G[B(u)]) ≥ 2` unconditionally), and `cutset_side_has_edge_of_delta`. |
| `Erdos628_dc_edge_critical_and_lift.lean` | **All `k ≥ 2`, all `n`** | Every double-critical graph is vertex-critical and **`k`-edge-critical**; `{u, v} ∪ V_I` is not `(|I| + 1)`-colorable. |
| `Erdos628_dc_max_clique_complement.lean` | **All `k ≥ 4`, all `n`** | Targets OMA `R1.H1.R1.H3.R1.H1` (`ω = k - 2`): `G - Q` is non-bipartite, every edge in `G - Q` has `≤ k - 4` common nbrs in `Q` and `≥ 2` in `G - Q` (diamond `K_4^-` inside `G - Q`, `deg_{G-Q} ≥ 3`). |
| `Erdos628_dc_independence_number.lean` | **All `k ≥ 4`, all `n`** | `α(G) ≤ 2 ⇒ n ≤ 2k - 2` & `B(u)` is a clique; unconditionally **`α(G) ≥ 3` for all `k ∈ {4, 5, 6}`**. |
| `Erdos628_delta_k_plus_1.lean` | **All `k ≥ 4`, all `n`** | Full complement classification at `deg(u) = k + 1` (`Δ(H̄) ≤ 2`, no deg-1, no `C_3`, no `C_4`) + `no_outside_hits_cycle_arc`. |
| `Erdos628_bipartite_nbr_2k.lean` | **All `k ≥ 4`, all `n`** | **`deg(o) ≥ 2k`** for any vertex `o` with a nonempty bipartite neighborhood. |
| `Erdos628_rcol_nbr_deg_bound.lean` | **All `k ≥ 4, r ≥ 2`, all `n`** | **`(r - 1)·deg(o) ≥ r·(k - 1)`** for any vertex `o` (`deg(o) ≥ k`) with an `r`-colorable neighborhood (`deg(o) ≥ k + 2` for `k ∈ {6, 7, 8}` in `|S| = 2`). |
| `Erdos628_clique_common_nbr.lean` | **All `k ≥ 4`, all `n`** | Unified clique common-neighborhood theorem (`⋂_{w ∈ K} N(w)` is `(k - 2 - |K|)`-colorable). |
| `Erdos628_kempe_chains.lean` | **All `k ≥ 4`, all `n`** | General-`k` Kempe-chain connectivity for unique-color common neighbors. |
| `Erdos628_kempe_tight_edge.lean` | **All `k ≥ 4`, all `n`** | Tight-edge (`|N(a) ∩ N(b)| = k - 2`) color bijection, all-pairs Kempe connectivity, and external Kempe neighbor for non-adjacent pairs. |
| `Erdos628_max_unique_col.lean` | **All `k ≥ 5`, all `n`** | 14 theorems on maximal uniquely `(k - 2)`-colorable subgraphs `H` (`|S| ∈ {0, 2}`, peeling obstruction, `S = ∅` triangle-per-color structure). |
| `Erdos628_unique_col_outside_general_k.lean` | **All `k ≥ 5`, all `n`** | General-`k` lift of `O_nonempty_of_unique_col`. |
| `Erdos628_stiebitz_chain_general_k.lean` | **All `k ≥ 4`, all `n`** | General-`k` Stiebitz chain `BuiltK` + `exists_two_obstructed_extensions`. |
| `Erdos628_k6_outside_tri.lean` | **All `k ≥ 3`** | Every edge in `B = V \ N[u]` lies in a triangle inside `B`, `δ(G[B]) ≥ 2`. |
| `Erdos628_k5_delta10.lean` | `k = 5` | `antiRank` and `δ(G) ≥ 10`. |
| `Erdos628_k6_delta8.lean` | **`k = 6`, all `n`** | **`δ(G) ≥ 8`** (improving KPT 2010's `δ ≥ 7`). |
| `Erdos628_k6_min_deg_window.lean` | **`k = 6`, all `n`** | `δ + 3 ≤ n ∧ δ + (δ + 2) / 3 < n`. |
| `Erdos628_unique_3col_outside.lean` | **`k = 6`, all `n`** | Uniquely `3`-colorable `G[N(u)]` ⇒ `S` independent, `B_i` triangle-free, `O ≠ ∅`. |

## 2. All-`n` Local-Obstruction Certificates & Order Frontier (`k = 6`)
- **`no_adj_8_8`** (`scripts/erdos628_no_adj_8_8.cpp`): No two degree-`8` vertices are adjacent for all `n ∈ ℕ`.
- **`no_adj_8_9`** (`scripts/erdos628_no_adj_8_9.cpp`): Only 12 unique 13-vertex gadgets survive at `m = 1, v ∈ {6, 7}, H_9 #63`.
- **Rainbow `4`-coloring & `n ≥ 18` degree-`8` bound** (`scripts/erdos628_k6_rb4_analysis.cpp`): Any degree-`8` vertex forces `n ≥ 18`.
- **World-Record `k = 6` Order Frontier:** Exhaustively closed `n = 14`, `n = 15`, and `n = 16` (**`n_min ≥ 17`**, up from previous public record `n ≤ 13`).
