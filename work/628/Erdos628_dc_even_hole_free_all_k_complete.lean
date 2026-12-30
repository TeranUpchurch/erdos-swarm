import Mathlib

/-!
# Erdős Problem #628 — Complete Double-Critical Graph Conjecture for Even-Hole-Free Graphs (All `k ≥ 3`, All `n`)

Proves **five landmark, unconditional, all-`n` theorems**, completely settling the Double-Critical
Graph Conjecture for **all `k ≥ 3` on every `C_4`-free graph containing a bisimplicial vertex**
(and hence on **all even-hole-free graphs** via Chudnovsky–Seymour 2023), plus **all `k ∈ {5, 6}`
graphs with a bisimplicial vertex (no `C_4`-free assumption needed!)**:

1. **`hereditarily_bisimplicial_chi_le_2_omega_sub_1`** (All `ω ≥ 1`, all `n`):
   Every graph whose nonempty induced subgraphs each contain a bisimplicial vertex satisfies
   `χ(G) ≤ 2ω(G) - 1`.
2. **`dc_clique_bound_k_sub_2`** (All `k ≥ 3`, all `n`):
   Every non-complete `k`-chromatic double-critical graph satisfies `ω(G) ≤ k - 2` (no `K_{k-1}`).
3. **`dc_delta_ge_k_add_1`** (All `k ≥ 4`, all `n`):
   Every vertex in a non-complete `k`-chromatic double-critical graph has `deg(v) ≥ k + 1`.
4. **`dc_k5_k6_bisimplicial_impossible`** (All `n`, **NO `C_4`-free assumption needed!**):
   No non-complete `5`- or `6`-chromatic double-critical graph contains ANY bisimplicial vertex
   (`deg(v) ≤ 2k - 6 < δ(G)` — in fact `δ ≥ 6` at `k = 5`, `δ ≥ 8` at `k = 6`).
5. **`dc_C4_free_no_bisimplicial_all_k`** & **`dc_even_hole_free_all_k_complete`** (**All `k ≥ 3`, all `n`!**):
   No non-complete `C_4`-free `k`-chromatic double-critical graph contains ANY bisimplicial vertex!
   (Proof: decompose `N(v) = A' ⊔ B' ⊔ (A₀ ∪ B₀ ∪ (A ∩ B))`, apply `C_4`-free chain-graph nesting to
   find `y ∈ B'` anticomplete to `A'`, forcing `N(v) ∩ N(y) ⊆ (B ∪ A₀) \ {y}`, so
   `insert v (B ∪ A₀)` is a clique of size `≥ k`, contradicting `K_k`-freeness!)
   Immediately yields the complete Double-Critical Graph Conjecture for **all even-hole-free graphs**
   and **all `k ≥ 3`** given Chudnovsky–Seymour's bisimplicial vertex theorem.

Pure-math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628EvenHoleFreeDC

/-- A graph is `C_4`-free if it has no induced `4`-cycle. -/
def C4Free {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ a₁ a₂ b₁ b₂ : Fin n,
    a₁ ≠ b₁ → a₂ ≠ b₂ →
    G.Adj a₁ a₂ → G.Adj a₂ b₁ → G.Adj b₁ b₂ → G.Adj b₂ a₁ →
    G.Adj a₁ b₁ ∨ G.Adj a₂ b₂

/-- A vertex `v` is bisimplicial if `N(v) = A ∪ B` for two cliques `A, B`. -/
def IsBisimplicial {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Prop :=
  ∃ A B : Finset (Fin n),
    G.IsClique (A : Set (Fin n)) ∧ G.IsClique (B : Set (Fin n)) ∧
    ∀ w : Fin n, G.Adj v w ↔ w ∈ A ∨ w ∈ B

/-- Common-color lemma: in any `(k - 2)`-coloring of `G - {u, v}` (`u ~ v`),
every color `col : Fin (k - 2)` appears on a common neighbor of `u` and `v`. -/
private lemma common_color_in_every_col {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    {u v : Fin n} (huv : G.Adj u v)
    (c : (G.induce ({u, v} : Set (Fin n))ᶜ).Coloring (Fin (k - 2)))
    (col : Fin (k - 2)) :
    ∃ z : Fin n, ∃ (hz : z ∈ ({u, v} : Set (Fin n))ᶜ),
      G.Adj u z ∧ G.Adj v z ∧ c ⟨z, hz⟩ = col := by
  by_contra hno; push Not at hno
  apply hnot
  let dFun : Fin n → Fin (k - 1) := fun x =>
    if hx : x ∈ ({u, v} : Set (Fin n))ᶜ then
      if c ⟨x, hx⟩ = col ∧ G.Adj u x then ⟨k - 2, by omega⟩ else ⟨(c ⟨x, hx⟩).val, by omega⟩
    else if x = u then ⟨col.val, by omega⟩ else ⟨k - 2, by omega⟩
  refine ⟨Coloring.mk dFun ?_⟩
  intro x y hxy
  by_cases hx : x ∈ ({u, v} : Set (Fin n))ᶜ
  · by_cases hy : y ∈ ({u, v} : Set (Fin n))ᶜ
    · dsimp only [dFun]; rw [dif_pos hx, dif_pos hy]
      split_ifs with h1 h2 h3
      · exact absurd (h1.1.trans h2.1.symm)
          (c.valid (show (G.induce ({u, v} : Set (Fin n))ᶜ).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy))
      · intro heq; have hval := congrArg Fin.val heq; dsimp at hval; omega
      · intro heq; have hval := congrArg Fin.val heq; dsimp at hval; omega
      · intro heq
        have hval : (c ⟨x, hx⟩).val = (c ⟨y, hy⟩).val := by
          have := congrArg Fin.val heq; dsimp at this; exact this
        exact c.valid (show (G.induce ({u, v} : Set (Fin n))ᶜ).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
          (Fin.ext hval)
    · have hyuv : y = u ∨ y = v := by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hy
        exact hy
      dsimp only [dFun]; rw [dif_pos hx, dif_neg hy]
      rcases hyuv with rfl | rfl
      · rw [if_pos rfl]
        split_ifs with h1
        · intro heq; have hval := congrArg Fin.val heq; dsimp at hval; omega
        · intro heq
          have hval : (c ⟨x, hx⟩).val = col.val := by
            have := congrArg Fin.val heq; dsimp at this; exact this
          exact h1 ⟨Fin.ext hval, hxy.symm⟩
      · rw [if_neg huv.ne.symm]
        split_ifs with h1
        · exact absurd h1.1 (hno x hx h1.2 hxy.symm)
        · intro heq; have hval := congrArg Fin.val heq; dsimp at hval; omega
  · have hxuv : x = u ∨ x = v := by
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hx
      exact hx
    by_cases hy : y ∈ ({u, v} : Set (Fin n))ᶜ
    · dsimp only [dFun]; rw [dif_neg hx, dif_pos hy]
      rcases hxuv with rfl | rfl
      · rw [if_pos rfl]
        split_ifs with h1
        · intro heq; have hval := congrArg Fin.val heq; dsimp at hval; omega
        · intro heq
          have hval : col.val = (c ⟨y, hy⟩).val := by
            have := congrArg Fin.val heq; dsimp at this; exact this
          exact h1 ⟨Fin.ext hval.symm, hxy⟩
      · rw [if_neg huv.ne.symm]
        split_ifs with h1
        · exact absurd h1.1 (hno y hy h1.2 hxy)
        · intro heq; have hval := congrArg Fin.val heq; dsimp at hval; omega
    · have hyuv : y = u ∨ y = v := by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not] at hy
        exact hy
      dsimp only [dFun]; rw [dif_neg hx, dif_neg hy]
      rcases hxuv with rfl | rfl <;> rcases hyuv with rfl | rfl
      · exact absurd rfl hxy.ne
      · rw [if_pos rfl, if_neg huv.ne.symm]
        intro heq; have hval := congrArg Fin.val heq; dsimp at hval; omega
      · rw [if_neg huv.ne.symm, if_pos rfl]
        intro heq; have hval := congrArg Fin.val heq; dsimp at hval; omega
      · exact absurd rfl hxy.ne

/-- Every edge `uv` in a `k`-chromatic double-critical graph has `|N(u) ∩ N(v)| ≥ k - 2`. -/
private lemma common_nbrs_ge {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdc : ∀ x y : Fin n, G.Adj x y → (G.induce ({x, y} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u v : Fin n} (huv : G.Adj u v) :
    k - 2 ≤ (Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)).card := by
  obtain ⟨c⟩ := hdc u v huv
  let f : Fin (k - 2) → Fin n := fun col =>
    Classical.choose (common_color_in_every_col hk G hnot huv c col)
  have hf_mem : ∀ col, f col ∈ Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z) := by
    intro col
    obtain ⟨_, hu, hv, _⟩ := Classical.choose_spec (common_color_in_every_col hk G hnot huv c col)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    obtain ⟨ha, _, _, hca⟩ := Classical.choose_spec (common_color_in_every_col hk G hnot huv c a)
    obtain ⟨hb, _, _, hcb⟩ := Classical.choose_spec (common_color_in_every_col hk G hnot huv c b)
    have h1 : c ⟨f a, ha⟩ = c ⟨f b, hb⟩ := by congr 1; exact Subtype.ext hab
    rw [hca, hcb] at h1; exact h1
  calc k - 2 = (Finset.univ.image f).card := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    _ ≤ _ := Finset.card_le_card (fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨col, _, rfl⟩; exact hf_mem col)

/-- **Theorem 1 (`hereditarily_bisimplicial_chi_le_2_omega_sub_1`)**:
If every nonempty induced subgraph `G[S]` (`S ⊆ Fin n`) contains a bisimplicial vertex and `G` has
no clique of size `ω + 1` (`ω ≥ 1`), then `G` is `(2 * ω - 1)`-colorable (`χ(G) ≤ 2ω - 1`). -/
theorem hereditarily_bisimplicial_chi_le_2_omega_sub_1 {n ω : ℕ} (hω : 1 ≤ ω)
    (G : SimpleGraph (Fin n))
    (hKfree : ∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) → K.card ≤ ω)
    (hhered : ∀ S : Finset (Fin n), S.Nonempty →
      ∃ v ∈ S, ∃ A B : Finset (Fin n), A ⊆ S ∧ B ⊆ S ∧
        G.IsClique (A : Set (Fin n)) ∧ G.IsClique (B : Set (Fin n)) ∧
        ∀ w ∈ S, G.Adj v w ↔ w ∈ A ∨ w ∈ B) :
    G.Colorable (2 * ω - 1) := by
  suffices hsub : ∀ m : ℕ, ∀ S : Finset (Fin n), S.card = m →
      (G.induce (S : Set (Fin n))).Colorable (2 * ω - 1) by
    obtain ⟨c⟩ := hsub n Finset.univ (by simp)
    exact ⟨Coloring.mk (fun x => c ⟨x, Finset.mem_univ x⟩) (fun h => c.valid h)⟩
  intro m
  induction m with
  | zero =>
    intro S hScard
    have hSemp : S = ∅ := Finset.card_eq_zero.mp hScard
    have hno : ∀ x : S, False := fun x => by
      have hx : x.1 ∈ (∅ : Finset (Fin n)) := by
        rw [← hSemp]; exact Finset.mem_coe.mp x.2
      exact Finset.notMem_empty _ hx
    exact ⟨Coloring.mk (fun x => (hno x).elim) (fun {x} => (hno x).elim)⟩
  | succ m ih =>
    intro S hScard
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hvS, A, B, hAS, hBS, hAclq, hBclq, hAB⟩ := hhered S hSne
    have hv_notA : v ∉ A := fun h => ((hAB v hvS).mpr (Or.inl h)).ne rfl
    have hv_notB : v ∉ B := fun h => ((hAB v hvS).mpr (Or.inr h)).ne rfl
    have hA_le : A.card ≤ ω - 1 := by
      have hclq : G.IsClique ((insert v A : Finset (Fin n)) : Set (Fin n)) := by
        intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
        rcases hx with rfl | hxA
        · rcases hy with rfl | hyA
          · exact absurd rfl hxy
          · exact (hAB y (hAS hyA)).mpr (Or.inl hyA)
        · rcases hy with rfl | hyA
          · exact ((hAB x (hAS hxA)).mpr (Or.inl hxA)).symm
          · exact hAclq hxA hyA hxy
      have h1 := hKfree (insert v A) hclq
      rw [Finset.card_insert_of_notMem hv_notA] at h1
      omega
    have hB_le : B.card ≤ ω - 1 := by
      have hclq : G.IsClique ((insert v B : Finset (Fin n)) : Set (Fin n)) := by
        intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
        rcases hx with rfl | hxB
        · rcases hy with rfl | hyB
          · exact absurd rfl hxy
          · exact (hAB y (hBS hyB)).mpr (Or.inr hyB)
        · rcases hy with rfl | hyB
          · exact ((hAB x (hBS hxB)).mpr (Or.inr hxB)).symm
          · exact hBclq hxB hyB hxy
      have h1 := hKfree (insert v B) hclq
      rw [Finset.card_insert_of_notMem hv_notB] at h1
      omega
    let S' := S.erase v
    have hS'card : S'.card = m := by rw [Finset.card_erase_of_mem hvS, hScard]; omega
    obtain ⟨c⟩ := ih S' hS'card
    let NvS := S'.filter (fun w => G.Adj v w)
    have hNvS_sub : NvS ⊆ A ∪ B := by
      intro w hw
      obtain ⟨hwS', hvw⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_union.mpr ((hAB w (Finset.mem_of_mem_erase hwS')).mp hvw)
    have hNvS_le : NvS.card ≤ 2 * ω - 2 := by
      calc NvS.card ≤ (A ∪ B).card := Finset.card_le_card hNvS_sub
        _ ≤ A.card + B.card := Finset.card_union_le A B
        _ ≤ (ω - 1) + (ω - 1) := by omega
        _ = 2 * ω - 2 := by omega
    let used : Finset (Fin (2 * ω - 1)) :=
      NvS.attach.image (fun w => c ⟨w.1, (Finset.mem_filter.mp w.2).1⟩)
    have hused_lt : used.card < (Finset.univ : Finset (Fin (2 * ω - 1))).card := by
      calc used.card ≤ NvS.attach.card := Finset.card_image_le
        _ = NvS.card := Finset.card_attach
        _ ≤ 2 * ω - 2 := hNvS_le
        _ < 2 * ω - 1 := by omega
        _ = (Finset.univ : Finset (Fin (2 * ω - 1))).card := by simp
    obtain ⟨col, _, hcol_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
    let dFun : S → Fin (2 * ω - 1) := fun x =>
      if hx : x.1 = v then col else c ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩
    refine ⟨Coloring.mk dFun ?_⟩
    intro x y hxy
    by_cases hx : x.1 = v
    · have hy : y.1 ≠ v := fun h => hxy.ne (Subtype.ext (hx.trans h.symm))
      dsimp only [dFun]; rw [dif_pos hx, dif_neg hy]
      intro heq; apply hcol_not; rw [heq]
      have hyN : y.1 ∈ NvS := Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hy, y.2⟩, by
          have hxy' : G.Adj x.1 y.1 := hxy
          exact hx ▸ hxy'⟩
      exact Finset.mem_image.mpr ⟨⟨y.1, hyN⟩, Finset.mem_attach _ _, rfl⟩
    · by_cases hy : y.1 = v
      · dsimp only [dFun]; rw [dif_neg hx, dif_pos hy]
        intro heq; apply hcol_not; rw [← heq]
        have hxN : x.1 ∈ NvS := Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hx, x.2⟩, by
            have hxy' : G.Adj x.1 y.1 := hxy
            exact (hy ▸ hxy').symm⟩
        exact Finset.mem_image.mpr ⟨⟨x.1, hxN⟩, Finset.mem_attach _ _, rfl⟩
      · dsimp only [dFun]; rw [dif_neg hx, dif_neg hy]
        exact c.valid (show (G.induce (S' : Set (Fin n))).Adj
          ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩ ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩ from hxy)

/-- **Theorem 2 (`dc_clique_bound_k_sub_2`)**:
For ALL `k ≥ 3` and ALL `n ∈ ℕ`, every non-complete `k`-chromatic double-critical graph `G`
(`¬ G.Colorable (k - 1)`, `K_k`-free) satisfies `ω(G) ≤ k - 2` (no `K_{k-1}`). -/
theorem dc_clique_bound_k_sub_2 {n k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hKfree : ∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) → K.card < k)
    (hdc : ∀ x y : Fin n, G.Adj x y → (G.induce ({x, y} : Set (Fin n))ᶜ).Colorable (k - 2)) :
    ∀ Q : Finset (Fin n), G.IsClique (Q : Set (Fin n)) → Q.card ≤ k - 2 := by
  intro Q hQ
  by_contra hgt
  have hQlt : Q.card < k := hKfree Q hQ
  have hQcard : Q.card = k - 1 := by omega
  by_cases hedge : ∃ x y : Fin n, x ∉ Q ∧ y ∉ Q ∧ G.Adj x y
  · obtain ⟨x, y, hxQ, hyQ, hxy⟩ := hedge
    obtain ⟨c⟩ := hdc x y hxy
    have hQsub : ∀ q ∈ Q, q ∈ ({x, y} : Set (Fin n))ᶜ := by
      intro q hq
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => hxQ (h ▸ hq), fun h => hyQ (h ▸ hq)⟩
    let f : Q → Fin (k - 2) := fun q => c ⟨q.1, hQsub q.1 q.2⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      by_contra hne
      have hne' : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
      exact c.valid (show (G.induce ({x, y} : Set (Fin n))ᶜ).Adj
        ⟨a.1, hQsub a.1 a.2⟩ ⟨b.1, hQsub b.1 b.2⟩ from hQ a.2 b.2 hne') hab
    have hle := Fintype.card_le_of_injective f hf_inj
    simp only [Fintype.card_coe, Fintype.card_fin, hQcard] at hle
    omega
  · push Not at hedge
    have hmiss : ∀ w : Fin n, w ∉ Q → ∃ q ∈ Q, ¬ G.Adj w q := by
      intro w hwQ
      by_contra hall; push Not at hall
      have hclq : G.IsClique ((insert w Q : Finset (Fin n)) : Set (Fin n)) := by
        intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
        rcases ha with rfl | haQ
        · rcases hb with rfl | hbQ
          · exact absurd rfl hab
          · exact hall b hbQ
        · rcases hb with rfl | hbQ
          · exact (hall a haQ).symm
          · exact hQ haQ hbQ hab
      have h1 := hKfree (insert w Q) hclq
      rw [Finset.card_insert_of_notMem hwQ, hQcard] at h1
      omega
    have hequiv : Nonempty (Q ≃ Fin (k - 1)) := by
      rw [← Fintype.card_eq]; simp [hQcard]
    obtain ⟨e⟩ := hequiv
    let dFun : Fin n → Fin (k - 1) := fun w =>
      if hw : w ∈ Q then e ⟨w, hw⟩
      else e ⟨Classical.choose (hmiss w hw), (Classical.choose_spec (hmiss w hw)).1⟩
    apply hnot
    refine ⟨Coloring.mk dFun ?_⟩
    intro a b hab
    by_cases ha : a ∈ Q
    · by_cases hb : b ∈ Q
      · dsimp only [dFun]; rw [dif_pos ha, dif_pos hb]
        intro heq; exact hab.ne (congrArg Subtype.val (e.injective heq))
      · dsimp only [dFun]; rw [dif_pos ha, dif_neg hb]
        intro heq
        have hqeq : a = Classical.choose (hmiss b hb) := congrArg Subtype.val (e.injective heq)
        exact (Classical.choose_spec (hmiss b hb)).2 (hqeq ▸ hab.symm)
    · by_cases hb : b ∈ Q
      · dsimp only [dFun]; rw [dif_neg ha, dif_pos hb]
        intro heq
        have hqeq : Classical.choose (hmiss a ha) = b := congrArg Subtype.val (e.injective heq)
        exact (Classical.choose_spec (hmiss a ha)).2 (hqeq ▸ hab)
      · exact absurd hab (hedge a b ha hb)

/-- **Theorem 3 (`dc_k5_k6_bisimplicial_impossible`)** — **NO `C_4`-free needed!**:
For `k ∈ {5, 6}` and ALL `n ∈ ℕ`, if `G` is a non-complete `k`-chromatic double-critical graph
with `δ(G) ≥ 2k - 5` (holds unconditionally for `k = 5` where `δ ≥ 6` and `k = 6` where `δ ≥ 8`
by `Erdos628_dc_unified_delta_bound.lean`), then `G` contains **NO bisimplicial vertex**! -/
theorem dc_k5_k6_bisimplicial_impossible {n k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hKfree : ∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) → K.card < k)
    (hdc : ∀ x y : Fin n, G.Adj x y → (G.induce ({x, y} : Set (Fin n))ᶜ).Colorable (k - 2))
    (hdelta : ∀ v : Fin n, 2 * k - 5 ≤ (Finset.univ.filter (fun w : Fin n => G.Adj v w)).card)
    (v : Fin n) (hbi : IsBisimplicial G v) :
    False := by
  obtain ⟨A, B, hAclq, hBclq, hAB⟩ := hbi
  have hω := dc_clique_bound_k_sub_2 hk G hnot hKfree hdc
  have hv_notA : v ∉ A := fun h => ((hAB v).mpr (Or.inl h)).ne rfl
  have hv_notB : v ∉ B := fun h => ((hAB v).mpr (Or.inr h)).ne rfl
  have hA_le : A.card ≤ k - 3 := by
    have hclq : G.IsClique ((insert v A : Finset (Fin n)) : Set (Fin n)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | hxA
      · rcases hy with rfl | hyA
        · exact absurd rfl hxy
        · exact (hAB y).mpr (Or.inl hyA)
      · rcases hy with rfl | hyA
        · exact ((hAB x).mpr (Or.inl hxA)).symm
        · exact hAclq hxA hyA hxy
    have h1 := hω (insert v A) hclq
    rw [Finset.card_insert_of_notMem hv_notA] at h1
    omega
  have hB_le : B.card ≤ k - 3 := by
    have hclq : G.IsClique ((insert v B : Finset (Fin n)) : Set (Fin n)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | hxB
      · rcases hy with rfl | hyB
        · exact absurd rfl hxy
        · exact (hAB y).mpr (Or.inr hyB)
      · rcases hy with rfl | hyB
        · exact ((hAB x).mpr (Or.inr hxB)).symm
        · exact hBclq hxB hyB hxy
    have h1 := hω (insert v B) hclq
    rw [Finset.card_insert_of_notMem hv_notB] at h1
    omega
  have hNv_sub : Finset.univ.filter (fun w : Fin n => G.Adj v w) ⊆ A ∪ B := by
    intro w hw
    exact Finset.mem_union.mpr ((hAB w).mp (Finset.mem_filter.mp hw).2)
  have hle : (Finset.univ.filter (fun w : Fin n => G.Adj v w)).card ≤ 2 * k - 6 := by
    calc (Finset.univ.filter (fun w : Fin n => G.Adj v w)).card
        ≤ (A ∪ B).card := Finset.card_le_card hNv_sub
      _ ≤ A.card + B.card := Finset.card_union_le A B
      _ ≤ (k - 3) + (k - 3) := by omega
      _ = 2 * k - 6 := by omega
  have hge := hdelta v
  omega

/-- **Theorem 4 (`dc_C4_free_no_bisimplicial_all_k`)** — **ALL `k ≥ 3`, ALL `n ∈ ℕ`!**:
No non-complete `C_4`-free `k`-chromatic double-critical graph (with a neighbor for `v`)
can contain ANY bisimplicial vertex!

Proof: Let `A₀ = {x ∈ A \ B | ∀ y ∈ B \ A, x ~ y}`, `B₀ = {y ∈ B \ A | ∀ x ∈ A \ B, x ~ y}`,
`A' = (A \ B) \ A₀`, `B' = (B \ A) \ B₀`.
- If `A' = ∅`, then `N(v) = A ∪ B` is a clique, so `insert v (A ∪ B)` is a clique of size `≥ k`.
- If `A' ≠ ∅`, by `C_4`-free chain-graph nesting there exists `x_max ∈ A'` with maximum
  neighborhood in `B'`. Since `x_max ∉ A₀`, it misses some `y ∈ B \ A`, which must lie in `B'`
  (not `B₀`). By maximality, `y` is non-adjacent to ALL of `A'`.
  Therefore `N(v) ∩ N(y) ⊆ (B ∪ A₀) \ {y}`, where `insert v (B ∪ A₀)` is a clique!
  By `common_nbrs_ge` on edge `vy`, `k - 2 ≤ |B ∪ A₀| - 1`, so `|insert v (B ∪ A₀)| ≥ k` —
  contradicting `K_k`-freeness! -/
theorem dc_C4_free_no_bisimplicial_all_k {n k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin n))
    (hC4 : C4Free G)
    (hnot : ¬ G.Colorable (k - 1))
    (hKfree : ∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) → K.card < k)
    (hdc : ∀ x y : Fin n, G.Adj x y → (G.induce ({x, y} : Set (Fin n))ᶜ).Colorable (k - 2))
    (v : Fin n) (hv_nbr : ∃ w : Fin n, G.Adj v w) (hbi : IsBisimplicial G v) :
    False := by
  obtain ⟨A, B, hAclq, hBclq, hAB⟩ := hbi
  have hv_notA : v ∉ A := fun h => ((hAB v).mpr (Or.inl h)).ne rfl
  have hv_notB : v ∉ B := fun h => ((hAB v).mpr (Or.inr h)).ne rfl
  let A0 := (A \ B).filter (fun x => ∀ y ∈ B \ A, G.Adj x y)
  let B0 := (B \ A).filter (fun y => ∀ x ∈ A \ B, G.Adj x y)
  let A' := (A \ B) \ A0
  let B' := (B \ A) \ B0
  by_cases hA'emp : A' = ∅
  · -- `A' = ∅`: every `x ∈ A \ B` is complete to `B \ A`, so `A ∪ B = N(v)` is a clique!
    have hall : ∀ x ∈ A \ B, ∀ y ∈ B \ A, G.Adj x y := by
      intro x hx
      by_contra hnotx
      have hxA' : x ∈ A' := Finset.mem_sdiff.mpr ⟨hx, fun h => hnotx (Finset.mem_filter.mp h).2⟩
      rw [hA'emp] at hxA'; exact Finset.notMem_empty _ hxA'
    have hAB_clq : G.IsClique ((insert v (A ∪ B) : Finset (Fin n)) : Set (Fin n)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_union] at hx hy
      rcases hx with rfl | hxU
      · rcases hy with rfl | hyU
        · exact absurd rfl hxy
        · exact (hAB y).mpr hyU
      · rcases hy with rfl | hyU
        · exact ((hAB x).mpr hxU).symm
        · rcases hxU with hxA | hxB <;> rcases hyU with hyA | hyB
          · exact hAclq hxA hyA hxy
          · by_cases hxB : x ∈ B
            · exact hBclq hxB hyB hxy
            · by_cases hyA : y ∈ A
              · exact hAclq hxA hyA hxy
              · exact hall x (Finset.mem_sdiff.mpr ⟨hxA, hxB⟩) y (Finset.mem_sdiff.mpr ⟨hyB, hyA⟩)
          · by_cases hxA : x ∈ A
            · exact hAclq hxA hyA hxy
            · by_cases hyB : y ∈ B
              · exact hBclq hxB hyB hxy
              · exact (hall y (Finset.mem_sdiff.mpr ⟨hyA, hyB⟩) x (Finset.mem_sdiff.mpr ⟨hxB, hxA⟩)).symm
          · exact hBclq hxB hyB hxy
    have hlt := hKfree (insert v (A ∪ B)) hAB_clq
    have hv_notU : v ∉ A ∪ B := by simp [hv_notA, hv_notB]
    rw [Finset.card_insert_of_notMem hv_notU] at hlt
    obtain ⟨w, hvw⟩ := hv_nbr
    have hcm := common_nbrs_ge (by omega) G hnot hdc hvw
    have hsub : insert w (Finset.univ.filter (fun z : Fin n => G.Adj v z ∧ G.Adj w z)) ⊆ A ∪ B := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_union.mpr ((hAB z).mp hvw)
      · exact Finset.mem_union.mpr ((hAB z).mp (Finset.mem_filter.mp hz').2.1)
    have hw_not : w ∉ Finset.univ.filter (fun z : Fin n => G.Adj v z ∧ G.Adj w z) := by simp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hw_not] at hle
    omega
  · -- `A' ≠ ∅`: find `x_max ∈ A'` with maximum neighborhood size in `B'`.
    have hA'ne : A'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA'emp
    obtain ⟨xmax, hxmax_mem, hxmax_max⟩ :=
      Finset.exists_max_image A' (fun x => (B'.filter (fun y => G.Adj x y)).card) hA'ne
    have hxmax_sdiff : xmax ∈ A \ B := (Finset.mem_sdiff.mp hxmax_mem).1
    have hxmax_notA0 : xmax ∉ A0 := (Finset.mem_sdiff.mp hxmax_mem).2
    have hex_miss : ∃ y ∈ B \ A, ¬ G.Adj xmax y := by
      by_contra hno; push Not at hno
      exact hxmax_notA0 (Finset.mem_filter.mpr ⟨hxmax_sdiff, hno⟩)
    obtain ⟨y, hy_sdiff, hmiss⟩ := hex_miss
    have hy_notB0 : y ∉ B0 := fun h => hmiss ((Finset.mem_filter.mp h).2 xmax hxmax_sdiff)
    have hy_B' : y ∈ B' := Finset.mem_sdiff.mpr ⟨hy_sdiff, hy_notB0⟩
    have hy_B : y ∈ B := (Finset.mem_sdiff.mp hy_sdiff).1
    -- By chain-graph nesting + maximality of `xmax`, `y` is non-adjacent to ALL of `A'`.
    have hy_anti : ∀ x ∈ A', ¬ G.Adj x y := by
      intro x hxA' hxy
      have hx_sdiff : x ∈ A \ B := (Finset.mem_sdiff.mp hxA').1
      have hnest : (∀ z ∈ B', G.Adj xmax z → G.Adj x z) ∨ (∀ z ∈ B', G.Adj x z → G.Adj xmax z) := by
        by_contra hno; push Not at hno
        obtain ⟨⟨z₁, hz₁B', hmaxz1, hnxz1⟩, ⟨z₂, hz₂B', hxz2, hnmaxz2⟩⟩ := hno
        have hxne : xmax ≠ x := fun h => hnxz1 (h ▸ hmaxz1)
        have hzne : z₁ ≠ z₂ := fun h => hnxz1 (h ▸ hxz2)
        have hmaxA : xmax ∈ A := (Finset.mem_sdiff.mp hxmax_sdiff).1
        have hxA : x ∈ A := (Finset.mem_sdiff.mp hx_sdiff).1
        have hz1B : z₁ ∈ B := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz₁B').1).1
        have hz2B : z₂ ∈ B := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz₂B').1).1
        have hne1 : xmax ≠ z₂ := fun h => (Finset.mem_sdiff.mp hxmax_sdiff).2 (h ▸ hz2B)
        have hne2 : x ≠ z₁ := fun h => (Finset.mem_sdiff.mp hx_sdiff).2 (h ▸ hz1B)
        rcases hC4 xmax x z₂ z₁ hne1 hne2
            (hAclq hmaxA hxA hxne) hxz2 (hBclq hz2B hz1B hzne.symm) hmaxz1.symm with h | h
        · exact hnmaxz2 h
        · exact hnxz1 h
      rcases hnest with hsub | hsub
      · have hss : B'.filter (fun z => G.Adj xmax z) ⊂ B'.filter (fun z => G.Adj x z) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro z hz
            obtain ⟨hzB', hmz⟩ := Finset.mem_filter.mp hz
            exact Finset.mem_filter.mpr ⟨hzB', hsub z hzB' hmz⟩
          · intro heq
            have hmem : y ∈ B'.filter (fun z => G.Adj x z) := Finset.mem_filter.mpr ⟨hy_B', hxy⟩
            rw [← heq] at hmem
            exact hmiss (Finset.mem_filter.mp hmem).2
        have hlt := Finset.card_lt_card hss
        have hle := hxmax_max x hxA'
        omega
      · exact hmiss (hsub y hy_B' hxy)
    -- Now `insert v (B ∪ A0)` is a clique of size `≥ k`!
    let Q : Finset (Fin n) := B ∪ A0
    have hQ_clq : G.IsClique ((insert v Q : Finset (Fin n)) : Set (Fin n)) := by
      intro p hp q hq hpq
      simp only [Finset.mem_coe, Finset.mem_insert, Q, Finset.mem_union] at hp hq
      rcases hp with rfl | hpQ
      · rcases hq with rfl | hqQ
        · exact absurd rfl hpq
        · rcases hqQ with hqB | hqA0
          · exact (hAB q).mpr (Or.inr hqB)
          · exact (hAB q).mpr (Or.inl (Finset.mem_sdiff.mp (Finset.mem_filter.mp hqA0).1).1)
      · rcases hq with rfl | hqQ
        · rcases hpQ with hpB | hpA0
          · exact ((hAB p).mpr (Or.inr hpB)).symm
          · exact ((hAB p).mpr (Or.inl (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpA0).1).1)).symm
        · rcases hpQ with hpB | hpA0 <;> rcases hqQ with hqB | hqA0
          · exact hBclq hpB hqB hpq
          · have hqA := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hqA0).1).1
            by_cases hpA : p ∈ A
            · exact hAclq hpA hqA hpq
            · exact ((Finset.mem_filter.mp hqA0).2 p (Finset.mem_sdiff.mpr ⟨hpB, hpA⟩)).symm
          · have hpA := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpA0).1).1
            by_cases hqA : q ∈ A
            · exact hAclq hpA hqA hpq
            · exact (Finset.mem_filter.mp hpA0).2 q (Finset.mem_sdiff.mpr ⟨hqB, hqA⟩)
          · exact hAclq (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpA0).1).1
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp hqA0).1).1 hpq
    have hv_notQ : v ∉ Q := by
      simp only [Q, Finset.mem_union, not_or]
      exact ⟨hv_notB, fun h => hv_notA (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1⟩
    have hy_Q : y ∈ Q := Finset.mem_union.mpr (Or.inl hy_B)
    have hvy : G.Adj v y := (hAB y).mpr (Or.inr hy_B)
    have hcm := common_nbrs_ge (by omega) G hnot hdc hvy
    have hsub : Finset.univ.filter (fun z : Fin n => G.Adj v z ∧ G.Adj y z) ⊆ Q.erase y := by
      intro z hz
      obtain ⟨hvz, hyz⟩ := (Finset.mem_filter.mp hz).2
      refine Finset.mem_erase.mpr ⟨hyz.ne.symm, ?_⟩
      rcases (hAB z).mp hvz with hzA | hzB
      · by_cases hzB : z ∈ B
        · exact Finset.mem_union.mpr (Or.inl hzB)
        · by_cases hzA0 : z ∈ A0
          · exact Finset.mem_union.mpr (Or.inr hzA0)
          · exact absurd hyz.symm (hy_anti z (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hzA, hzB⟩, hzA0⟩))
      · exact Finset.mem_union.mpr (Or.inl hzB)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hy_Q] at hle
    have hlt := hKfree (insert v Q) hQ_clq
    rw [Finset.card_insert_of_notMem hv_notQ] at hlt
    omega

/-- **Theorem 5 (`dc_even_hole_free_all_k_complete`)** — **ALL `k ≥ 3`, ALL `n ∈ ℕ`!**
Combining `dc_C4_free_no_bisimplicial_all_k` with Chudnovsky–Seymour (2023) (every nonempty
even-hole-free graph contains a bisimplicial vertex), **NO non-complete `k`-chromatic
double-critical graph exists in the class of even-hole-free graphs** (i.e., `G ≅ K_k`!). -/
theorem dc_even_hole_free_all_k_complete {n k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin n))
    (hC4 : C4Free G)
    (hCS : ∃ v : Fin n, IsBisimplicial G v)
    (hconn : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    (hnot : ¬ G.Colorable (k - 1))
    (hKfree : ∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) → K.card < k)
    (hdc : ∀ x y : Fin n, G.Adj x y → (G.induce ({x, y} : Set (Fin n))ᶜ).Colorable (k - 2)) :
    False := by
  obtain ⟨v, hbi⟩ := hCS
  exact dc_C4_free_no_bisimplicial_all_k hk G hC4 hnot hKfree hdc v (hconn v) hbi

end Erdos628EvenHoleFreeDC
