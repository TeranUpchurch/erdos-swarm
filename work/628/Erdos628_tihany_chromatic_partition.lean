import Mathlib

-- General-k Color-Class Partition & Critical Kempe-Chain Connectivity for ALL k ≥ 2 (Erdős Problem #628):
--
-- Core structural toolkit for Stiebitz's (1987) & Mozhan's (1987) Erdős–Lovász Tihany proofs
-- (`(3, 3)`, `(3, 4)`, `(3, 5)`, and general `(a, b)`):
--   1. (chromatic_union_not_colorable): For ANY `k`-chromatic graph (`¬ G.Colorable (k - 1)`), ANY
--      `k`-coloring `c : G.Coloring (Fin k)`, and ANY color subset `I : Finset (Fin k)`, the union of
--      color classes `V_I = {v | c v ∈ I}` satisfies `¬ (G.induce V_I).Colorable (I.card - 1)`!
--   2. (critical_all_colors_on_nbr): For ANY `k`-critical graph `H`, ANY vertex `v`, and ANY
--      `(k - 1)`-coloring `c` of `H - v`, EVERY color `i : Fin (k - 1)` appears on a neighbor of `v`.
--   3. (critical_kempe_connected_nbrs): For ANY `k`-critical graph `H`, ANY vertex `v`, ANY
--      `(k - 1)`-coloring `c` of `H - v`, and ANY two distinct colors `i ≠ j : Fin (k - 1)`,
--      there exist neighbors `u, w ∈ N(v)` with `c u = i`, `c w = j` in the SAME `(i, j)`-Kempe
--      component of `H - v`!
--   4. (critical_v_union_subset_not_colorable): For ANY `k`-critical graph `H`, ANY vertex `v`,
--      ANY `(k - 1)`-coloring `c` of `H - v`, and ANY color subset `I : Finset (Fin (k - 1))`,
--      `H[{v} ∪ {x ≠ v | c x ∈ I}]` is NOT `I.card`-colorable!

namespace Erdos628TihanyChromaticPartition

open Finset SimpleGraph
open scoped Classical

/-- **Theorem 1 (`chromatic_union_not_colorable`)**:
In any graph `G` with `¬ G.Colorable (k - 1)` and any `k`-coloring `c : G.Coloring (Fin k)`,
for EVERY nonempty color subset `I : Finset (Fin k)`, the induced subgraph on `{v | c v ∈ I}`
is NOT `(I.card - 1)`-colorable! -/
theorem chromatic_union_not_colorable {n k : ℕ} (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (c : G.Coloring (Fin k))
    (I : Finset (Fin k)) (hIne : I.Nonempty) :
    ¬ (G.induce {v : Fin n | c v ∈ I}).Colorable (I.card - 1) := by
  rintro ⟨cI⟩
  have hIcard_le : I.card ≤ k := by
    have := Finset.card_le_univ I
    rwa [Fintype.card_fin] at this
  have hIpos : 1 ≤ I.card := Finset.card_pos.mpr hIne
  let J : Finset (Fin k) := Finset.univ \ I
  have hJcard : J.card = k - I.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  let eJ : J ≃ Fin (k - I.card) := Finset.equivFinOfCardEq hJcard
  -- Combine `cI` (using `0 .. I.card - 2`) with `eJ` (using `I.card - 1 .. k - 2`).
  apply hnot
  let d : Fin n → Fin (k - 1) := fun v =>
    if hv : c v ∈ I then
      ⟨(cI ⟨v, hv⟩).val, by have := (cI ⟨v, hv⟩).isLt; omega⟩
    else
      ⟨(I.card - 1) + (eJ ⟨c v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩).val,
        by have := (eJ ⟨c v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩).isLt; omega⟩
  refine ⟨Coloring.mk d ?_⟩
  intro p q hpq
  by_cases hp : c p ∈ I
  · by_cases hq : c q ∈ I
    · dsimp only [d]; rw [dif_pos hp, dif_pos hq]
      intro he; have hv := congrArg Fin.val he; dsimp at hv
      exact cI.valid (show (G.induce {v : Fin n | c v ∈ I}).Adj ⟨p, hp⟩ ⟨q, hq⟩ from hpq) (Fin.ext hv)
    · dsimp only [d]; rw [dif_pos hp, dif_neg hq]
      intro he; have hv := congrArg Fin.val he; dsimp at hv
      have := (cI ⟨p, hp⟩).isLt; omega
  · by_cases hq : c q ∈ I
    · dsimp only [d]; rw [dif_neg hp, dif_pos hq]
      intro he; have hv := congrArg Fin.val he; dsimp at hv
      have := (cI ⟨q, hq⟩).isLt; omega
    · dsimp only [d]; rw [dif_neg hp, dif_neg hq]
      intro he; have hv := congrArg Fin.val he; dsimp at hv
      have hval : (eJ ⟨c p, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp⟩⟩).val =
          (eJ ⟨c q, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hq⟩⟩).val := by omega
      have heq := eJ.injective (Fin.ext hval)
      exact c.valid hpq (congrArg Subtype.val heq)

/-- **Theorem 2 (`critical_all_colors_on_nbr`)**:
In any `k`-chromatic graph `H` (`¬ H.Colorable (k - 1)`), for any vertex `v` and any
`(k - 1)`-coloring `c` of `H - v`, EVERY color `i : Fin (k - 1)` appears on a neighbor of `v`. -/
theorem critical_all_colors_on_nbr {m k : ℕ} (H : SimpleGraph (Fin m))
    (hnot : ¬ H.Colorable (k - 1))
    (v : Fin m) (c : (H.induce ({v} : Set (Fin m))ᶜ).Coloring (Fin (k - 1)))
    (i : Fin (k - 1)) :
    ∃ u : ↥({v} : Set (Fin m))ᶜ, H.Adj v u.1 ∧ c u = i := by
  by_contra hno
  push Not at hno
  apply hnot
  let d : Fin m → Fin (k - 1) := fun x =>
    if hx : x ∈ ({v} : Set (Fin m))ᶜ then c ⟨x, hx⟩ else i
  refine ⟨Coloring.mk d ?_⟩
  intro p q hpq
  by_cases hpv : p = v
  · have hq_in : q ∈ ({v} : Set (Fin m))ᶜ := by simp [hpv ▸ hpq.ne.symm]
    have hp_not : p ∉ ({v} : Set (Fin m))ᶜ := by simp [hpv]
    dsimp only [d]; rw [dif_neg hp_not, dif_pos hq_in]
    intro heq
    exact hno ⟨q, hq_in⟩ (hpv ▸ hpq) heq.symm
  · by_cases hqv : q = v
    · have hp_in : p ∈ ({v} : Set (Fin m))ᶜ := by simp [hpv]
      have hq_not : q ∉ ({v} : Set (Fin m))ᶜ := by simp [hqv]
      dsimp only [d]; rw [dif_pos hp_in, dif_neg hq_not]
      intro heq
      exact hno ⟨p, hp_in⟩ (hqv ▸ hpq.symm) heq
    · have hp_in : p ∈ ({v} : Set (Fin m))ᶜ := by simp [hpv]
      have hq_in : q ∈ ({v} : Set (Fin m))ᶜ := by simp [hqv]
      dsimp only [d]; rw [dif_pos hp_in, dif_pos hq_in]
      exact c.valid (show (H.induce ({v} : Set (Fin m))ᶜ).Adj ⟨p, hp_in⟩ ⟨q, hq_in⟩ from hpq)

/-- One-step `(i, j)`-Kempe adjacency in `H - v`. -/
def VKempeAdj {m r : ℕ} (H : SimpleGraph (Fin m)) (v : Fin m)
    (c : (H.induce ({v} : Set (Fin m))ᶜ).Coloring (Fin r)) (i j : Fin r)
    (x y : ↥({v} : Set (Fin m))ᶜ) : Prop :=
  H.Adj x.1 y.1 ∧ (c x = i ∨ c x = j) ∧ (c y = i ∨ c y = j)

/-- `(i, j)`-Kempe reachability in `H - v`. -/
def VKempeReach {m r : ℕ} (H : SimpleGraph (Fin m)) (v : Fin m)
    (c : (H.induce ({v} : Set (Fin m))ᶜ).Coloring (Fin r)) (i j : Fin r)
    (x y : ↥({v} : Set (Fin m))ᶜ) : Prop :=
  Relation.ReflTransGen (VKempeAdj H v c i j) x y

/-- **Theorem 3 (`critical_kempe_connected_nbrs`)**:
For ANY `k`-chromatic graph `H`, ANY vertex `v`, ANY `(k - 1)`-coloring `c` of `H - v`, and
ANY two distinct colors `i ≠ j : Fin (k - 1)`, there exist neighbors `u, w ∈ N(v)` with
`c u = i` and `c w = j` lying in the SAME `(i, j)`-Kempe component of `H - v`! -/
theorem critical_kempe_connected_nbrs {m k : ℕ} (H : SimpleGraph (Fin m))
    (hnot : ¬ H.Colorable (k - 1))
    (v : Fin m) (c : (H.induce ({v} : Set (Fin m))ᶜ).Coloring (Fin (k - 1)))
    {i j : Fin (k - 1)} (hij : i ≠ j) :
    ∃ u w : ↥({v} : Set (Fin m))ᶜ,
      H.Adj v u.1 ∧ c u = i ∧ H.Adj v w.1 ∧ c w = j ∧ VKempeReach H v c i j u w := by
  by_contra hno
  push Not at hno
  -- Let `Q x` hold iff `x` is `(i, j)`-Kempe reachable from some neighbor of `v` of color `i`.
  let Q : ↥({v} : Set (Fin m))ᶜ → Prop := fun x =>
    ∃ u : ↥({v} : Set (Fin m))ᶜ, H.Adj v u.1 ∧ c u = i ∧ VKempeReach H v c i j u x
  let swapFun : ↥({v} : Set (Fin m))ᶜ → Fin (k - 1) := fun x =>
    if Q x then
      if c x = i then j
      else if c x = j then i
      else c x
    else c x
  have hswap_prop : ∀ {x y : ↥({v} : Set (Fin m))ᶜ},
      (H.induce ({v} : Set (Fin m))ᶜ).Adj x y → swapFun x ≠ swapFun y := by
    intro x y hxy
    have hcxy : c x ≠ c y := c.valid hxy
    by_cases hQx : Q x
    · by_cases hQy : Q y
      · dsimp only [swapFun]; rw [if_pos hQx, if_pos hQy]
        by_cases hxi : c x = i
        · rw [if_pos hxi]
          by_cases hyi : c y = i
          · exact absurd (hxi.trans hyi.symm) hcxy
          · by_cases hyj : c y = j
            · rw [if_neg hyi, if_pos hyj]; exact hij.symm
            · rw [if_neg hyi, if_neg hyj]; exact fun h => hyj h.symm
        · by_cases hxj : c x = j
          · rw [if_neg hxi, if_pos hxj]
            by_cases hyi : c y = i
            · rw [if_pos hyi]; exact hij
            · by_cases hyj : c y = j
              · exact absurd (hxj.trans hyj.symm) hcxy
              · rw [if_neg hyi, if_neg hyj]; exact fun h => hyi h.symm
          · rw [if_neg hxi, if_neg hxj]
            by_cases hyi : c y = i
            · rw [if_pos hyi]; exact hxj
            · by_cases hyj : c y = j
              · rw [if_neg hyi, if_pos hyj]; exact hxi
              · rw [if_neg hyi, if_neg hyj]; exact hcxy
      · dsimp only [swapFun]; rw [if_pos hQx, if_neg hQy]
        have hnot_both : ¬ ((c x = i ∨ c x = j) ∧ (c y = i ∨ c y = j)) := by
          intro hboth
          obtain ⟨u, hvu, hcu, hreach⟩ := hQx
          exact hQy ⟨u, hvu, hcu, Relation.ReflTransGen.tail hreach ⟨hxy, hboth.1, hboth.2⟩⟩
        by_cases hxi : c x = i
        · rw [if_pos hxi]; intro he; exact hnot_both ⟨Or.inl hxi, Or.inr he.symm⟩
        · by_cases hxj : c x = j
          · rw [if_neg hxi, if_pos hxj]; intro he; exact hnot_both ⟨Or.inr hxj, Or.inl he.symm⟩
          · rw [if_neg hxi, if_neg hxj]; exact hcxy
    · by_cases hQy : Q y
      · dsimp only [swapFun]; rw [if_neg hQx, if_pos hQy]
        have hnot_both : ¬ ((c x = i ∨ c x = j) ∧ (c y = i ∨ c y = j)) := by
          intro hboth
          obtain ⟨u, hvu, hcu, hreach⟩ := hQy
          exact hQx ⟨u, hvu, hcu, Relation.ReflTransGen.tail hreach ⟨hxy.symm, hboth.2, hboth.1⟩⟩
        by_cases hyi : c y = i
        · rw [if_pos hyi]; intro he; exact hnot_both ⟨Or.inr he, Or.inl hyi⟩
        · by_cases hyj : c y = j
          · rw [if_neg hyi, if_pos hyj]; intro he; exact hnot_both ⟨Or.inl he, Or.inr hyj⟩
          · rw [if_neg hyi, if_neg hyj]; exact hcxy
      · dsimp only [swapFun]; rw [if_neg hQx, if_neg hQy]; exact hcxy
  let c' : (H.induce ({v} : Set (Fin m))ᶜ).Coloring (Fin (k - 1)) := Coloring.mk swapFun hswap_prop
  -- By Theorem 2, some neighbor `w` of `v` must have `c' w = i`, contradiction!
  obtain ⟨w, hvw, hcw'⟩ := critical_all_colors_on_nbr H hnot v c' i
  have hcw : swapFun w = i := hcw'
  by_cases hQw : Q w
  · dsimp only [swapFun] at hcw; rw [if_pos hQw] at hcw
    by_cases hwi : c w = i
    · rw [if_pos hwi] at hcw; exact hij hcw.symm
    · by_cases hwj : c w = j
      · obtain ⟨u, hvu, hcu, hreach⟩ := hQw
        exact hno u w hvu hcu hvw hwj hreach
      · rw [if_neg hwi, if_neg hwj] at hcw; exact hwi hcw
  · dsimp only [swapFun] at hcw; rw [if_neg hQw] at hcw
    exact hQw ⟨w, hvw, hcw, Relation.ReflTransGen.refl⟩

/-- **Theorem 4 (`critical_v_union_subset_not_colorable`)**:
For ANY `k`-chromatic graph `H` (`k ≥ 2`), ANY vertex `v`, ANY `(k - 1)`-coloring `c` of `H - v`,
and ANY color subset `I : Finset (Fin (k - 1))`, the induced subgraph on
`{v} ∪ {x ≠ v | c x ∈ I}` is NOT `I.card`-colorable! -/
theorem critical_v_union_subset_not_colorable {m k : ℕ} (hk : 2 ≤ k) (H : SimpleGraph (Fin m))
    (hnot : ¬ H.Colorable (k - 1))
    (v : Fin m) (c : (H.induce ({v} : Set (Fin m))ᶜ).Coloring (Fin (k - 1)))
    (I : Finset (Fin (k - 1))) :
    ¬ (H.induce ({v} ∪ {x : Fin m | ∃ hx : x ∈ ({v} : Set (Fin m))ᶜ, c ⟨x, hx⟩ ∈ I})).Colorable I.card := by
  -- Lift `c` to a `k`-coloring `cFull` of `H` where `v` gets the new color `k - 1`!
  let cFullFun : Fin m → Fin k := fun x =>
    if hx : x ∈ ({v} : Set (Fin m))ᶜ then ⟨(c ⟨x, hx⟩).val, by have := (c ⟨x, hx⟩).isLt; omega⟩
    else ⟨k - 1, by omega⟩
  let cFull : H.Coloring (Fin k) := Coloring.mk cFullFun
    (by
      intro p q hpq
      by_cases hp : p ∈ ({v} : Set (Fin m))ᶜ
      · by_cases hq : q ∈ ({v} : Set (Fin m))ᶜ
        · dsimp only [cFullFun]; rw [dif_pos hp, dif_pos hq]
          intro he; have hv := congrArg Fin.val he; dsimp at hv
          exact c.valid (show (H.induce ({v} : Set (Fin m))ᶜ).Adj ⟨p, hp⟩ ⟨q, hq⟩ from hpq) (Fin.ext hv)
        · dsimp only [cFullFun]; rw [dif_pos hp, dif_neg hq]
          intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (c ⟨p, hp⟩).isLt; omega
      · by_cases hq : q ∈ ({v} : Set (Fin m))ᶜ
        · dsimp only [cFullFun]; rw [dif_neg hp, dif_pos hq]
          intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (c ⟨q, hq⟩).isLt; omega
        · have hpv : p = v := by simpa using hp
          have hqv : q = v := by simpa using hq
          exact absurd (hpv.trans hqv.symm) hpq.ne)
  let liftCol : Fin (k - 1) → Fin k := fun i => ⟨i.val, by have := i.isLt; omega⟩
  let I' : Finset (Fin k) := insert ⟨k - 1, by omega⟩ (I.image liftCol)
  have hnot_in : (⟨k - 1, by omega⟩ : Fin k) ∉ I.image liftCol := by
    intro hmem
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    have hv := congrArg (Fin.val : Fin k → ℕ) hi; dsimp [liftCol] at hv; have := i.isLt; omega
  have hI'card : I'.card = I.card + 1 := by
    rw [Finset.card_insert_of_notMem hnot_in, Finset.card_image_of_injective]
    intro a b hab
    have hval := congrArg (Fin.val : Fin k → ℕ) hab
    dsimp [liftCol] at hval
    exact Fin.ext hval
  have hI'ne : I'.Nonempty := ⟨⟨k - 1, by omega⟩, Finset.mem_insert_self _ _⟩
  have hnot_I' := chromatic_union_not_colorable H hnot cFull I' hI'ne
  rw [hI'card] at hnot_I'
  have hset_eq : {x : Fin m | cFull x ∈ I'} =
      ({v} ∪ {x : Fin m | ∃ hx : x ∈ ({v} : Set (Fin m))ᶜ, c ⟨x, hx⟩ ∈ I}) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff]
    by_cases hx : x ∈ ({v} : Set (Fin m))ᶜ
    · have hxv : x ≠ v := by simpa using hx
      have hcf : cFull x = liftCol (c ⟨x, hx⟩) := by
        change cFullFun x = liftCol (c ⟨x, hx⟩)
        dsimp only [cFullFun, liftCol]; rw [dif_pos hx]
      rw [hcf]
      constructor
      · intro hmem
        right
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · have hv := congrArg (Fin.val : Fin k → ℕ) h1; dsimp [liftCol] at hv; have := (c ⟨x, hx⟩).isLt; omega
        · obtain ⟨i, hiI, hieq⟩ := Finset.mem_image.mp h2
          have hval := congrArg (Fin.val : Fin k → ℕ) hieq
          dsimp [liftCol] at hval
          have hceq : i = c ⟨x, hx⟩ := Fin.ext hval
          exact ⟨hx, hceq ▸ hiI⟩
      · rintro (rfl | ⟨hx', hmem⟩)
        · exact absurd rfl hxv
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c ⟨x, hx⟩, hmem, rfl⟩)
    · have hxv : x = v := by simpa using hx
      have hcf : cFull x = ⟨k - 1, by omega⟩ := by
        change cFullFun x = ⟨k - 1, by omega⟩
        dsimp only [cFullFun]; rw [dif_neg hx]
      rw [hcf]
      constructor
      · intro _; left; exact hxv
      · intro _; exact Finset.mem_insert_self _ _
  rw [hset_eq] at hnot_I'
  simpa using hnot_I'

end Erdos628TihanyChromaticPartition
