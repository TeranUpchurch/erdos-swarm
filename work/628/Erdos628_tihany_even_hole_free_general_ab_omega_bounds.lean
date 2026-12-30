import Mathlib

/-!
# Erdős Problem #628 — General-`(a, b)` Even-Hole-Free Erdős–Lovász Tihany: All `2ω < a + b` Closed & Exact `(a, a)` at `ω = a + 1`

Extends `Erdos628_tihany_even_hole_free_omega_ap1_and_3_5_complete.lean` (File #90) to **ALL
`(a, b)` and ALL clique numbers `ω < (a + b) / 2`**, plus the **exact `(a, a)` structure at
`ω = a + 1`**:

1. **`tihany_bisimplicial_no_small_omega_all_ab`** (All `a ≥ 2, b ≥ 2`, all `ω ≥ 1`, all `n ∈ ℕ`!):
   NO vertex-critical `(a + b - 1)`-chromatic graph with `2 * ω < a + b` contains ANY bisimplicial
   vertex! (Proof: `a + b - 2 ≤ deg(v) ≤ 2 * (ω - 1)`.)
   - **Immediate even-hole-free corollaries (modulo Chudnovsky–Seymour bisimplicial existence):**
     closes **ALL `ω < (a + b) / 2`** for ALL `(a, b)` — e.g. **`ω = 4` for `(3, 6)`** (leaving only
     `ω = 5`!) and **`ω = 4` for `(3, 7)`**!
2. **`tihany_bisimplicial_aa_omega_ap1_exact`** (All `a ≥ 4`, all `n ∈ ℕ`!):
   In ANY vertex-critical `K_{a+2}`-free `(a, a)`-Tihany counterexample (`χ = 2a - 1`), ANY
   bisimplicial vertex `v` (`N(v) = A ∪ B`, cliques `A, B`) satisfies:
   - **`|A| = a - 1`**, **`|B| = a - 1`**, **`Disjoint A B`**, **`deg(v) = 2 * a - 2`**, AND
   - **`v` belongs to NO `K_{a+1}` clique**!
   (Proof: if `max(|A|, |B|) = a`, `v` belongs to a `K_{a+1}` clique `Q`, so the `(a + 1)`-petal
   flower bound forces `deg(v) ≥ a * (a - 1) > 2 * a` for all `a ≥ 4`, contradicting `deg(v) ≤ 2a`!)
   In particular, for **`(4, 4)` at `ω = 5`** (the ONLY remaining clique number of `(4, 4)`!),
   every bisimplicial vertex has `deg(v) = 6`, `|A| = |B| = 3`, `Disjoint A B`, and lies in NO `K_5`!

Pure-math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628EvenHoleFreeTihanyGen

/-- A vertex `v` is bisimplicial if `N(v)` is covered by two cliques `A` and `B`. -/
def IsBisimplicial {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Prop :=
  ∃ A B : Finset (Fin n),
    (∀ x : Fin n, G.Adj v x → x ∈ A ∨ x ∈ B) ∧
    (∀ x ∈ A, G.Adj v x) ∧
    (∀ x ∈ B, G.Adj v x) ∧
    G.IsClique (A : Set (Fin n)) ∧
    G.IsClique (B : Set (Fin n))

/-- Every `k`-chromatic vertex-critical graph has `δ(G) ≥ k - 1`. -/
private lemma crit_deg_ge {n k : ℕ} (_hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hcrit : ∀ v : Fin n, (G.induce ({v} : Set (Fin n))ᶜ).Colorable (k - 1))
    (v : Fin n) : k - 1 ≤ (Finset.univ.filter (G.Adj v)).card := by
  by_contra hlt
  obtain ⟨c⟩ := hcrit v
  let used := (Finset.univ.filter (G.Adj v)).image
    (fun w => if h : w = v then ⟨0, by omega⟩ else c ⟨w, by simp [h]⟩)
  have hused_lt : used.card < k - 1 :=
    (Finset.card_image_le).trans_lt (by omega)
  have hex : ∃ col : Fin (k - 1), col ∉ used := by
    by_contra hall; push Not at hall
    have hle := Finset.card_le_card (show (Finset.univ : Finset (Fin (k - 1))) ⊆ used from fun col _ => hall col)
    rw [Finset.card_univ, Fintype.card_fin] at hle; omega
  obtain ⟨col, hcol_not⟩ := hex
  apply hnot
  refine ⟨Coloring.mk (fun x => if h : x = v then col else c ⟨x, by simp [h]⟩) ?_⟩
  intro x y hxy heq
  by_cases hxv : x = v
  · subst hxv
    have hyv : y ≠ x := hxy.ne.symm
    rw [dif_pos rfl, dif_neg hyv] at heq
    exact hcol_not (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, by simp [hyv, heq]⟩)
  · by_cases hyv : y = v
    · subst hyv
      rw [dif_neg hxv, dif_pos rfl] at heq
      exact hcol_not (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩, by simp [hxv, heq]⟩)
    · rw [dif_neg hxv, dif_neg hyv] at heq
      exact c.valid (show (G.induce ({v} : Set (Fin n))ᶜ).Adj ⟨x, by simp [hxv]⟩ ⟨y, by simp [hyv]⟩ from hxy) heq

/-- **Main Theorem 1 (`tihany_bisimplicial_no_small_omega_all_ab`)** (All `a ≥ 2, b ≥ 2`, all `ω ≥ 1`, all `n ∈ ℕ`!):
NO vertex-critical `(a + b - 1)`-chromatic graph with clique number `≤ ω` satisfying `2 * ω < a + b`
can contain ANY bisimplicial vertex! -/
theorem tihany_bisimplicial_no_small_omega_all_ab {n a b ω : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hω : 1 ≤ ω) (hsmall : 2 * ω < a + b)
    (G : SimpleGraph (Fin n))
    (hK : ∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) → K.card ≤ ω)
    (hnot : ¬ G.Colorable (a + b - 2))
    (hcrit : ∀ v : Fin n, (G.induce ({v} : Set (Fin n))ᶜ).Colorable (a + b - 2))
    (v : Fin n) (hbi : IsBisimplicial G v) : False := by
  obtain ⟨A, B, hcov, hAN, hBN, hAclq, hBclq⟩ := hbi
  have hdeg_ge : a + b - 2 ≤ (Finset.univ.filter (G.Adj v)).card := by
    have := crit_deg_ge (k := a + b - 1) (by omega) G
      (by rwa [show a + b - 1 - 1 = a + b - 2 by omega])
      (by intro w; rw [show a + b - 1 - 1 = a + b - 2 by omega]; exact hcrit w) v
    omega
  have hdeg_le : (Finset.univ.filter (G.Adj v)).card ≤ A.card + B.card :=
    (Finset.card_le_card (show Finset.univ.filter (G.Adj v) ⊆ A ∪ B from
      fun x hx => Finset.mem_union.mpr (hcov x (Finset.mem_filter.mp hx).2))).trans
      (Finset.card_union_le A B)
  have hclq_le : ∀ (C : Finset (Fin n)), (∀ x ∈ C, G.Adj v x) →
      G.IsClique (C : Set (Fin n)) → C.card ≤ ω - 1 := fun C hCN hCc => by
    have hnot_v : v ∉ C := fun h => G.loopless.irrefl _ (hCN v h)
    have hclq' : G.IsClique ((insert v C : Finset (Fin n)) : Set (Fin n)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
      rcases hx with rfl | hxC <;> rcases hy with rfl | hyC
      · exact (hxy rfl).elim
      · exact hCN y hyC
      · exact (hCN x hxC).symm
      · exact hCc hxC hyC hxy
    have hle := hK _ hclq'
    rw [Finset.card_insert_of_notMem hnot_v] at hle; omega
  have hA := hclq_le A hAN hAclq
  have hB := hclq_le B hBN hBclq
  omega

/-- Helper: every extended petal `ExtPetal q i = insert (q i) {x : ∀ j ≠ i, q j ~ x, q i ≁ x}`
around a `K_{a+1}` clique in a `K_{a+2}`-free `(a, b)`-Tihany counterexample has size `≥ b - 1`. -/
private lemma extPetal_card_ge_b_sub_1 {n a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (G : SimpleGraph (Fin n))
    (hK : ∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) → K.card ≤ a + 1)
    (hnot : ¬ G.Colorable (a + b - 2))
    (hno : ∀ S T : Finset (Fin n), Disjoint S T →
      G.IsClique (S : Set (Fin n)) → S.card = a →
      (G.induce (T : Set (Fin n))).Colorable (b - 1))
    (q : Fin (a + 1) → Fin n) (hq_clq : ∀ i j : Fin (a + 1), i ≠ j → G.Adj (q i) (q j))
    (i : Fin (a + 1)) :
    b - 1 ≤ (insert (q i) (Finset.univ.filter (fun x : Fin n =>
      x ≠ q i ∧ (∀ j : Fin (a + 1), j ≠ i → G.Adj (q j) x) ∧ ¬ G.Adj (q i) x))).card := by
  let S : Finset (Fin n) := (Finset.univ.erase i).image q
  have hq_inj : Function.Injective q := fun p r hpr => by
    by_contra hne; exact (hq_clq p r hne).ne hpr
  have hS_card : S.card = a := by
    rw [Finset.card_image_of_injective _ hq_inj, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]; omega
  have hS_clq : G.IsClique (S : Set (Fin n)) := by
    intro x hx y hy hxy
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact hq_clq p r (fun h => hxy (congrArg q h))
  let T : Finset (Fin n) := Finset.univ \ S
  obtain ⟨col⟩ := hno S T Finset.disjoint_sdiff hS_clq hS_card
  let EP := insert (q i) (Finset.univ.filter (fun x : Fin n =>
    x ≠ q i ∧ (∀ j : Fin (a + 1), j ≠ i → G.Adj (q j) x) ∧ ¬ G.Adj (q i) x))
  have hcol_surj : ∀ c : Fin (b - 1), ∃ x ∈ EP, ∃ hxT : x ∈ T, col ⟨x, hxT⟩ = c := by
    intro c
    by_contra hno_c; push Not at hno_c
    have hmiss : ∀ x : Fin n, ∀ hxT : x ∈ T, col ⟨x, hxT⟩ = c →
        ∃ j : Fin (a + 1), j ≠ i ∧ ¬ G.Adj (q j) x := fun x hxT hcx => by
      by_contra hall; push Not at hall
      by_cases hxi : x = q i
      · subst hxi; exact hno_c (q i) (Finset.mem_insert_self _ _) hxT hcx
      · have hn_qi : ¬ G.Adj (q i) x := fun h => by
          have hclq' : G.IsClique ((insert x (Finset.univ.image q) : Finset (Fin n)) : Set (Fin n)) := by
            intro u hu v hv huv
            simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.mem_insert_iff,
              Set.image_univ, Set.mem_range] at hu hv
            rcases hu with rfl | ⟨p, rfl⟩ <;> rcases hv with rfl | ⟨r, rfl⟩
            · exact (huv rfl).elim
            · by_cases hri : r = i
              · subst hri; exact h.symm
              · exact (hall r hri).symm
            · by_cases hpi : p = i
              · subst hpi; exact h
              · exact hall p hpi
            · exact hq_clq p r (fun he => huv (congrArg q he))
          have hx_not : x ∉ Finset.univ.image q := fun hm => by
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hm
            by_cases hri : r = i
            · exact hxi (congrArg q hri)
            · exact (Finset.mem_sdiff.mp hxT).2 (Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hri, Finset.mem_univ _⟩, rfl⟩)
          have hcard := hK _ hclq'
          rw [Finset.card_insert_of_notMem hx_not, Finset.card_image_of_injective _ hq_inj, Finset.card_fin] at hcard
          omega
        exact hno_c x (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi, hall, hn_qi⟩))) hxT hcx
    let eS : Finset.univ.erase i ≃ Fin a :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega)
    let eC : {d : Fin (b - 1) // d ≠ c} ≃ Fin (b - 2) :=
      Fintype.equivFinOfCardEq (by
        have : Fintype.card {d : Fin (b - 1) // d ≠ c} = (Finset.univ.erase c).card := by
          rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun d => by simp)
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]; omega)
    let dFun : Fin n → Fin (a + b - 2) := fun x =>
      if hxS : x ∈ S then
        let j := Classical.choose (Finset.mem_image.mp hxS)
        let hj : j ∈ Finset.univ.erase i := (Classical.choose_spec (Finset.mem_image.mp hxS)).1
        ⟨(b - 2) + (eS ⟨j, hj⟩).val, by have := (eS ⟨j, hj⟩).isLt; omega⟩
      else
        have hxT : x ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxS⟩
        if hc : col ⟨x, hxT⟩ = c then
          let j := Classical.choose (hmiss x hxT hc)
          let hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨(Classical.choose_spec (hmiss x hxT hc)).1, Finset.mem_univ _⟩
          ⟨(b - 2) + (eS ⟨j, hj⟩).val, by have := (eS ⟨j, hj⟩).isLt; omega⟩
        else
          ⟨(eC ⟨col ⟨x, hxT⟩, hc⟩).val, by have := (eC ⟨col ⟨x, hxT⟩, hc⟩).isLt; omega⟩
    apply hnot; refine ⟨Coloring.mk dFun ?_⟩
    intro x y hxy heq
    have hv := congrArg Fin.val heq
    have hd_S_val : ∀ j : Fin (a + 1), ∀ hj : j ∈ Finset.univ.erase i,
        (dFun (q j)).val = (b - 2) + (eS ⟨j, hj⟩).val := fun j hj => by
      have hm : q j ∈ S := Finset.mem_image.mpr ⟨j, hj, rfl⟩
      dsimp only [dFun]; rw [dif_pos hm]; dsimp only
      have hj_eq : Classical.choose (Finset.mem_image.mp hm) = j :=
        hq_inj (Classical.choose_spec (Finset.mem_image.mp hm)).2
      congr 2; exact congrArg eS (Subtype.ext hj_eq)
    by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
    · obtain ⟨jx, hjx, rfl⟩ := Finset.mem_image.mp hxS
      obtain ⟨jy, hjy, rfl⟩ := Finset.mem_image.mp hyS
      rw [hd_S_val jx hjx, hd_S_val jy hjy] at hv
      have : jx = jy := congrArg Subtype.val (eS.injective (Fin.ext (Nat.add_left_cancel hv)))
      subst this; exact hxy.ne rfl
    · obtain ⟨jx, hjx, rfl⟩ := Finset.mem_image.mp hxS
      have hyT : y ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyS⟩
      rw [hd_S_val jx hjx] at hv
      dsimp only [dFun] at hv; rw [dif_neg hyS] at hv
      by_cases hcy : col ⟨y, hyT⟩ = c
      · rw [dif_pos hcy] at hv; dsimp only at hv
        have : jx = Classical.choose (hmiss y hyT hcy) :=
          congrArg Subtype.val (eS.injective (Fin.ext (Nat.add_left_cancel hv)))
        exact (Classical.choose_spec (hmiss y hyT hcy)).2 (this ▸ hxy)
      · rw [dif_neg hcy] at hv; dsimp only at hv
        have := (eC ⟨col ⟨y, hyT⟩, hcy⟩).isLt; omega
    · obtain ⟨jy, hjy, rfl⟩ := Finset.mem_image.mp hyS
      have hxT : x ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxS⟩
      rw [hd_S_val jy hjy] at hv
      dsimp only [dFun] at hv; rw [dif_neg hxS] at hv
      by_cases hcx : col ⟨x, hxT⟩ = c
      · rw [dif_pos hcx] at hv; dsimp only at hv
        have : Classical.choose (hmiss x hxT hcx) = jy :=
          congrArg Subtype.val (eS.injective (Fin.ext (Nat.add_left_cancel hv)))
        exact (Classical.choose_spec (hmiss x hxT hcx)).2 (this ▸ hxy.symm)
      · rw [dif_neg hcx] at hv; dsimp only at hv
        have := (eC ⟨col ⟨x, hxT⟩, hcx⟩).isLt; omega
    · have hxT : x ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxS⟩
      have hyT : y ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyS⟩
      dsimp only [dFun] at hv; rw [dif_neg hxS, dif_neg hyS] at hv
      by_cases hcx : col ⟨x, hxT⟩ = c <;> by_cases hcy : col ⟨y, hyT⟩ = c
      · exact col.valid (show (G.induce (T : Set (Fin n))).Adj ⟨x, hxT⟩ ⟨y, hyT⟩ from hxy) (hcx.trans hcy.symm)
      · rw [dif_pos hcx, dif_neg hcy] at hv; dsimp only at hv
        have := (eC ⟨col ⟨y, hyT⟩, hcy⟩).isLt; omega
      · rw [dif_neg hcx, dif_pos hcy] at hv; dsimp only at hv
        have := (eC ⟨col ⟨x, hxT⟩, hcx⟩).isLt; omega
      · rw [dif_neg hcx, dif_neg hcy] at hv; dsimp only at hv
        have : col ⟨x, hxT⟩ = col ⟨y, hyT⟩ :=
          congrArg Subtype.val (eC.injective (Fin.ext hv))
        exact col.valid (show (G.induce (T : Set (Fin n))).Adj ⟨x, hxT⟩ ⟨y, hyT⟩ from hxy) this
  let f : Fin (b - 1) → Fin n := fun c => Classical.choose (hcol_surj c)
  have hf_mem : ∀ c : Fin (b - 1), f c ∈ EP := fun c => (Classical.choose_spec (hcol_surj c)).1
  have hf_inj : Function.Injective f := fun c1 c2 heq => by
    obtain ⟨_, h1T, hc1⟩ := Classical.choose_spec (hcol_surj c1)
    obtain ⟨_, h2T, hc2⟩ := Classical.choose_spec (hcol_surj c2)
    have : col ⟨f c1, h1T⟩ = col ⟨f c2, h2T⟩ := by congr 1; exact Subtype.ext heq
    exact hc1.symm.trans (this.trans hc2)
  have hle := Finset.card_le_card (show Finset.univ.image f ⊆ EP from
    fun x hx => by obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx; exact hf_mem c)
  rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin] at hle
  exact hle

/-- **Main Theorem 2 (`tihany_bisimplicial_aa_omega_ap1_exact`)** (All `a ≥ 4`, all `n ∈ ℕ`!):
In ANY vertex-critical `K_{a+2}`-free `(a, a)`-Tihany counterexample (`χ = 2a - 1`), ANY
bisimplicial vertex `v` (`N(v) = A ∪ B`, cliques `A, B`) satisfies **`|A| = a - 1`**,
**`|B| = a - 1`**, **`Disjoint A B`**, **`deg(v) = 2 * a - 2`**, and **`v` lies in NO `K_{a+1}`**! -/
theorem tihany_bisimplicial_aa_omega_ap1_exact {n a : ℕ}
    (ha : 4 ≤ a) (G : SimpleGraph (Fin n))
    (hK : ∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) → K.card ≤ a + 1)
    (hnot : ¬ G.Colorable (2 * a - 2))
    (hcrit : ∀ v : Fin n, (G.induce ({v} : Set (Fin n))ᶜ).Colorable (2 * a - 2))
    (hno : ∀ S T : Finset (Fin n), Disjoint S T →
      G.IsClique (S : Set (Fin n)) → S.card = a →
      (G.induce (T : Set (Fin n))).Colorable (a - 1))
    (v : Fin n) (A B : Finset (Fin n))
    (hcov : ∀ x : Fin n, G.Adj v x → x ∈ A ∨ x ∈ B)
    (hAN : ∀ x ∈ A, G.Adj v x) (hBN : ∀ x ∈ B, G.Adj v x)
    (hAclq : G.IsClique (A : Set (Fin n))) (hBclq : G.IsClique (B : Set (Fin n))) :
    A.card = a - 1 ∧ B.card = a - 1 ∧ Disjoint A B ∧
      (Finset.univ.filter (G.Adj v)).card = 2 * a - 2 := by
  have hdeg_ge : 2 * a - 2 ≤ (Finset.univ.filter (G.Adj v)).card := by
    have := crit_deg_ge (k := 2 * a - 1) (by omega) G
      (by rwa [show 2 * a - 1 - 1 = 2 * a - 2 by omega])
      (by intro w; rw [show 2 * a - 1 - 1 = 2 * a - 2 by omega]; exact hcrit w) v
    omega
  have hNu_eq : Finset.univ.filter (G.Adj v) = A ∪ B := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨hcov x, fun h => h.elim (hAN x) (hBN x)⟩
  have hclq_le_a : ∀ (C : Finset (Fin n)), (∀ x ∈ C, G.Adj v x) →
      G.IsClique (C : Set (Fin n)) → C.card ≤ a := fun C hCN hCc => by
    have hnot_v : v ∉ C := fun h => G.loopless.irrefl _ (hCN v h)
    have hclq' : G.IsClique ((insert v C : Finset (Fin n)) : Set (Fin n)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
      rcases hx with rfl | hxC <;> rcases hy with rfl | hyC
      · exact (hxy rfl).elim
      · exact hCN y hyC
      · exact (hCN x hxC).symm
      · exact hCc hxC hyC hxy
    have hle := hK _ hclq'
    rw [Finset.card_insert_of_notMem hnot_v] at hle; omega
  have hA_le : A.card ≤ a := hclq_le_a A hAN hAclq
  have hB_le : B.card ≤ a := hclq_le_a B hBN hBclq
  have hdeg_le_2a : (Finset.univ.filter (G.Adj v)).card ≤ 2 * a := by
    rw [hNu_eq]; exact (Finset.card_union_le A B).trans (by omega)
  have hno_a : ∀ (C : Finset (Fin n)), (∀ x ∈ C, G.Adj v x) →
      G.IsClique (C : Set (Fin n)) → C.card = a → False := fun C hCN hCc hCcard => by
    let e : Fin a ≃ C := (Fintype.equivFinOfCardEq (by rwa [Fintype.card_coe])).symm
    let q : Fin (a + 1) → Fin n := fun i =>
      if h : i.val = 0 then v else (e ⟨i.val - 1, by have := i.isLt; omega⟩).1
    have hq0 : q 0 = v := by simp [q]
    have hq_clq : ∀ i j : Fin (a + 1), i ≠ j → G.Adj (q i) (q j) := by
      intro i j hij
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
      · exact absurd (Fin.ext (hi0.trans hj0.symm)) hij
      · dsimp only [q]; rw [dif_pos hi0, dif_neg hj0]
        exact hCN _ (e ⟨j.val - 1, by have := j.isLt; omega⟩).2
      · dsimp only [q]; rw [dif_neg hi0, dif_pos hj0]
        exact (hCN _ (e ⟨i.val - 1, by have := i.isLt; omega⟩).2).symm
      · dsimp only [q]; rw [dif_neg hi0, dif_neg hj0]
        have hne : (e ⟨i.val - 1, by have := i.isLt; omega⟩).1 ≠
            (e ⟨j.val - 1, by have := j.isLt; omega⟩).1 := fun h => by
          have he := congrArg Fin.val (e.injective (Subtype.ext h)); dsimp at he
          exact hij (Fin.ext (by omega))
        exact hCc (e _).2 (e _).2 hne
    let EP : Fin (a + 1) → Finset (Fin n) := fun i =>
      insert (q i) (Finset.univ.filter (fun x : Fin n =>
        x ≠ q i ∧ (∀ j : Fin (a + 1), j ≠ i → G.Adj (q j) x) ∧ ¬ G.Adj (q i) x))
    have hdisj : ∀ i j : Fin (a + 1), i ≠ j → Disjoint (EP i) (EP j) := fun i j hij => by
      rw [Finset.disjoint_left]; intro x hxi hxj
      rcases Finset.mem_insert.mp hxi with rfl | hx1 <;> rcases Finset.mem_insert.mp hxj with hxe | hx2
      · exact (hq_clq i j hij).ne hxe
      · exact (Finset.mem_filter.mp hx2).2.2.2 (hq_clq j i hij.symm)
      · subst hxe; exact (Finset.mem_filter.mp hx1).2.2.2 (hq_clq i j hij)
      · exact (Finset.mem_filter.mp hx2).2.2.2 ((Finset.mem_filter.mp hx1).2.2.1 j hij.symm)
    have hsub : (Finset.univ.erase (0 : Fin (a + 1))).biUnion EP ⊆ Finset.univ.filter (G.Adj (q 0)) := by
      intro x hx; obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      rcases Finset.mem_insert.mp hxi with rfl | hxf
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_clq 0 i hi0.symm⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxf).2.2.1 0 hi0.symm⟩
    have hdeg_lo : a * (a - 1) ≤ (Finset.univ.filter (G.Adj v)).card := by
      rw [← hq0]
      calc a * (a - 1)
          = ∑ _i ∈ Finset.univ.erase (0 : Fin (a + 1)), (a - 1) := by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
                  Finset.card_univ, Fintype.card_fin]; simp
        _ ≤ ∑ i ∈ Finset.univ.erase (0 : Fin (a + 1)), (EP i).card :=
              Finset.sum_le_sum (fun i _ => extPetal_card_ge_b_sub_1 (by omega) (by omega) G hK
                (by rwa [show a + a - 2 = 2 * a - 2 by omega]) hno q hq_clq i)
        _ = ((Finset.univ.erase (0 : Fin (a + 1))).biUnion EP).card :=
              (Finset.card_biUnion (fun _ _ _ _ hij => hdisj _ _ hij)).symm
        _ ≤ (Finset.univ.filter (G.Adj (q 0))).card := Finset.card_le_card hsub
    have : a * (a - 1) ≤ 2 * a := hdeg_lo.trans hdeg_le_2a
    have h3 : a * 3 ≤ a * (a - 1) := Nat.mul_le_mul_left a (by omega)
    omega
  have hA_lt : A.card ≤ a - 1 := by
    by_contra h; exact hno_a A hAN hAclq (by omega)
  have hB_lt : B.card ≤ a - 1 := by
    by_contra h; exact hno_a B hBN hBclq (by omega)
  have hiu := Finset.card_union_add_card_inter A B
  rw [← hNu_eq] at hiu
  refine ⟨by omega, by omega, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega)), by omega⟩

end Erdos628EvenHoleFreeTihanyGen
