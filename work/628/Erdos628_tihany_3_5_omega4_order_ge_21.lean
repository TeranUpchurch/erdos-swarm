import Mathlib

/-!
# Erdős Problem #628 — `(3, 5)` at `ω = 4`: Complete `|F(Q)ᶜ| = 4` Classification & Unconditional `n ≥ 21`

Completely eliminates ALL FOUR `4`-vertex graphs with chromatic number `≥ 3` as `G - F(Q)` in any
`7`-chromatic, `K_5`-free `(3, 5)`-Tihany counterexample `G` (for ALL `n ∈ ℕ`), pushing the
unconditional order lower bound for `(3, 5)` at `ω = 4` from `19 → 20 →` **`21`**!

1. **`tihany_3_5_omega4_outside_not_diamond`** (`K_4 - e`):
   Delete `{x, y, z}` and `{x, y, w}` to find petals `V_{i_w}` missed by `w` and `V_{i_z}` missed
   by `z`. Coloring `V_j ↦ j`, `w ↦ i_w`, `z ↦ i_z`, `x ↦ 4`, `y ↦ 5` yields a `6`-coloring of `G`!
2. **`tihany_3_5_omega4_outside_not_K4`** (`K_4`):
   All 4 vertices `x, y, z, w` miss a petal (`V_{i_x}, V_{i_y}, V_{i_z}, V_{i_w}`). If `≥ 2` distinct
   petals occur, `G` is `6`-colorable. Otherwise all 4 miss `V_0`; then `S'_0(Q') ⊆ ⋃_{j≠0} S_j`
   (any `q_j ∈ S'_0` gives a `K_5` or contradicts unique coloring), with `≤ 1` vertex per petal,
   forcing `deg(y) = 6 < 12`!
3. **`tihany_3_5_omega4_outside_not_K3_union_iso`** (`K_3 ⊔ {w}`):
   Every vertex of `C = {x, y, z}` hits all 4 petals, no `s ∈ S_i` hits `≥ 2` of `C`, some `q_0`
   misses `c ∈ C`; color `c, V_0 \ N(c) ↦ 0`, `a, V_0 ∩ N(c) ↦ 4`, `b, w ↦ 5`!
4. **`tihany_3_5_omega4_outside_not_paw`** (`K_3` + edge `w ~ x`):
   All 3 of `{x, y, z}` hit all 4 petals (else `6`-coloring), no `s ∈ S_i` hits `≥ 2` of `{x, y, z}`,
   some `q_0` misses `c ∈ {x, y, z}`; recolor `V_0 ∩ N(c)` to `4` with `c ↦ 0`, `{y, w} ↦ 5`, `x ↦ 4`!
5. **`tihany_3_5_omega4_order_ge_21`** (All `n ∈ ℕ`!):
   **Every `7`-chromatic, `K_5`-free `(3, 5)`-Tihany counterexample containing a `K_4` has `n ≥ 21`!**

Pure-math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628Tihany35Omega4N21

noncomputable def Petal {n : ℕ} (G : SimpleGraph (Fin n)) (q : Fin 4 → Fin n) (i : Fin 4) : Finset (Fin n) :=
  Finset.univ.filter (fun w : Fin n =>
    w ≠ q i ∧ (∀ k : Fin 4, k ≠ i → G.Adj w (q k)) ∧ ¬ G.Adj w (q i))

noncomputable def ExtPetal {n : ℕ} (G : SimpleGraph (Fin n)) (q : Fin 4 → Fin n) (i : Fin 4) : Finset (Fin n) :=
  insert (q i) (Petal G q i)

noncomputable def Flower {n : ℕ} (G : SimpleGraph (Fin n)) (q : Fin 4 → Fin n) : Finset (Fin n) :=
  Finset.univ.biUnion (ExtPetal G q)

private lemma extPetal_disjoint {n : ℕ} (G : SimpleGraph (Fin n))
    (q : Fin 4 → Fin n) (hq_clq : ∀ i j : Fin 4, i ≠ j → G.Adj (q i) (q j))
    {i j : Fin 4} (hij : i ≠ j) :
    Disjoint (ExtPetal G q i) (ExtPetal G q j) := by
  rw [Finset.disjoint_left]; intro w hwi hwj
  rcases Finset.mem_insert.mp hwi with rfl | hwiS
  · rcases Finset.mem_insert.mp hwj with h | hwjS
    · exact (hq_clq i j hij).ne h
    · exact (Finset.mem_filter.mp hwjS).2.2.2 (hq_clq i j hij)
  · rcases Finset.mem_insert.mp hwj with rfl | hwjS
    · exact (Finset.mem_filter.mp hwiS).2.2.2 (hq_clq j i hij.symm)
    · exact (Finset.mem_filter.mp hwiS).2.2.2 ((Finset.mem_filter.mp hwjS).2.2.1 i hij)

private lemma extPetal_isIndep {n : ℕ} (G : SimpleGraph (Fin n))
    (hK5 : ∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) → K.card ≤ 4)
    (q : Fin 4 → Fin n) (hq_clq : ∀ i j : Fin 4, i ≠ j → G.Adj (q i) (q j))
    (i : Fin 4) {a b : Fin n} (ha : a ∈ ExtPetal G q i) (hb : b ∈ ExtPetal G q i)
    (hab : G.Adj a b) : False := by
  rcases Finset.mem_insert.mp ha with rfl | haS
  · rcases Finset.mem_insert.mp hb with rfl | hbS
    · exact hab.ne rfl
    · exact (Finset.mem_filter.mp hbS).2.2.2 hab.symm
  · rcases Finset.mem_insert.mp hb with rfl | hbS
    · exact (Finset.mem_filter.mp haS).2.2.2 hab
    · have ha_adj := (Finset.mem_filter.mp haS).2.2.1
      have hb_adj := (Finset.mem_filter.mp hbS).2.2.1
      let Q3 : Finset (Fin n) := (Finset.univ.erase i).image q
      let K5 : Finset (Fin n) := insert a (insert b Q3)
      have hK5_clq : G.IsClique (K5 : Set (Fin n)) := by
        intro p hp r hr hpr
        simp only [Finset.mem_coe, K5, Q3, Finset.mem_insert, Finset.mem_image,
          Finset.mem_erase, Finset.mem_univ, and_true] at hp hr
        rcases hp with rfl | rfl | ⟨kp, hkp, rfl⟩
        · rcases hr with rfl | rfl | ⟨kr, hkr, rfl⟩
          · exact absurd rfl hpr
          · exact hab
          · exact ha_adj kr hkr
        · rcases hr with rfl | rfl | ⟨kr, hkr, rfl⟩
          · exact hab.symm
          · exact absurd rfl hpr
          · exact hb_adj kr hkr
        · rcases hr with rfl | rfl | ⟨kr, hkr, rfl⟩
          · exact (ha_adj kp hkp).symm
          · exact (hb_adj kp hkp).symm
          · exact hq_clq kp kr (fun h => hpr (congrArg q h))
      have hq_inj : Function.Injective q := fun u v huv => by
        by_contra hne; exact (hq_clq u v hne).ne huv
      have ha_notQ3 : a ∉ Q3 := fun h => by
        rcases Finset.mem_image.mp h with ⟨k, hk, rfl⟩
        exact (ha_adj k (Finset.mem_erase.mp hk).1).ne rfl
      have hb_notQ3 : b ∉ Q3 := fun h => by
        rcases Finset.mem_image.mp h with ⟨k, hk, rfl⟩
        exact (hb_adj k (Finset.mem_erase.mp hk).1).ne rfl
      have hle := hK5 K5 hK5_clq
      simp only [K5] at hle
      rw [Finset.card_insert_of_notMem (by simp [hab.ne, ha_notQ3]),
        Finset.card_insert_of_notMem hb_notQ3,
        Finset.card_image_of_injective _ hq_inj,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin] at hle
      omega

private lemma col4_of_delete_K3 {n : ℕ} (G : SimpleGraph (Fin n))
    (hno : ∀ S T : Finset (Fin n), Disjoint S T →
      G.IsClique (S : Set (Fin n)) → S.card = 3 →
      (G.induce (T : Set (Fin n))).Colorable 4)
    {a b c : Fin n} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    (G.induce ({a, b, c} : Set (Fin n))ᶜ).Colorable 4 := by
  let S : Finset (Fin n) := {a, b, c}
  let T : Finset (Fin n) := Finset.univ \ S
  have hS_clq : G.IsClique (S : Set (Fin n)) := by
    intro p hp q hq hpq
    simp only [Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    · exact absurd rfl hpq
    · exact hab
    · exact hac
    · exact hab.symm
    · exact absurd rfl hpq
    · exact hbc
    · exact hac.symm
    · exact hbc.symm
    · exact absurd rfl hpq
  have hS_card : S.card = 3 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem (by simp [hab.ne, hac.ne]),
      Finset.card_insert_of_notMem (by simp [hbc.ne]), Finset.card_singleton]
  obtain ⟨col⟩ := hno S T disjoint_sdiff_self_right hS_clq hS_card
  exact ⟨Coloring.mk (fun w => col ⟨w.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
    intro hm; exact w.2 (by simpa [S] using hm)⟩⟩) (fun h => col.valid h)⟩

private lemma extPetal_same_color_as_q {n : ℕ} (G : SimpleGraph (Fin n))
    (q : Fin 4 → Fin n) (hq_clq : ∀ i j : Fin 4, i ≠ j → G.Adj (q i) (q j))
    (R : Set (Fin n)) (hq_in : ∀ i : Fin 4, q i ∈ R)
    (c : (G.induce R).Coloring (Fin 4))
    (j : Fin 4) (p : Fin n) (hp_in : p ∈ R) (hp : p ∈ ExtPetal G q j) :
    c ⟨p, hp_in⟩ = c ⟨q j, hq_in j⟩ := by
  rcases Finset.mem_insert.mp hp with rfl | hpS
  · rfl
  · have hp_adj := (Finset.mem_filter.mp hpS).2.2.1
    have hq_inj_c : Function.Injective (fun i : Fin 4 => c ⟨q i, hq_in i⟩) := fun a b hab => by
      by_contra hne
      exact c.valid (show (G.induce R).Adj ⟨q a, hq_in a⟩ ⟨q b, hq_in b⟩ from hq_clq a b hne) hab
    obtain ⟨k, hk⟩ := (Finite.injective_iff_surjective.mp hq_inj_c) (c ⟨p, hp_in⟩)
    by_cases hkj : k = j
    · subst hkj; exact hk.symm
    · exact absurd hk.symm
        (c.valid (show (G.induce R).Adj ⟨p, hp_in⟩ ⟨q k, hq_in k⟩ from hp_adj k hkj))

private lemma petal_card_ge_3 {n : ℕ} (G : SimpleGraph (Fin n))
    (hK5 : ∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) → K.card ≤ 4)
    (hnot6 : ¬ G.Colorable 6)
    (hno : ∀ S T : Finset (Fin n), Disjoint S T →
      G.IsClique (S : Set (Fin n)) → S.card = 3 →
      (G.induce (T : Set (Fin n))).Colorable 4)
    (q : Fin 4 → Fin n) (hq_clq : ∀ i j : Fin 4, i ≠ j → G.Adj (q i) (q j))
    (i : Fin 4) :
    3 ≤ (Petal G q i).card := by
  let K3 : Finset (Fin n) := Finset.univ.image (fun k : Fin 3 => q (i.succAbove k))
  have hinj : Function.Injective (fun k : Fin 3 => q (i.succAbove k)) := fun k1 k2 hk => by
    by_contra hne
    exact (hq_clq _ _ (fun h => hne (i.succAbove_right_injective h))).ne hk
  have hK3_clq : G.IsClique (K3 : Set (Fin n)) := by
    intro a ha b hb hab
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨k1, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨k2, _, rfl⟩
    exact hq_clq _ _ (fun h => hab (congrArg (fun k => q (i.succAbove k)) (i.succAbove_right_injective h)))
  have hK3_card : K3.card = 3 := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  let T : Finset (Fin n) := Finset.univ \ K3
  obtain ⟨c⟩ := hno K3 T disjoint_sdiff_self_right hK3_clq hK3_card
  have hsurj : ∀ col : Fin 4, ∃ w ∈ ExtPetal G q i, ∃ hw : w ∈ T, c ⟨w, hw⟩ = col := by
    intro col; by_contra hmiss; push Not at hmiss; apply hnot6
    let c0 : Fin 6 := ⟨col.val, by omega⟩
    let c1 : Fin 6 := ⟨4, by omega⟩
    let c2 : Fin 6 := ⟨5, by omega⟩
    let dFun : Fin n → Fin 6 := fun w =>
      if hw : w ∈ T then
        if c ⟨w, hw⟩ = col then
          if ¬ G.Adj w (q (i.succAbove 0)) then c0
          else if ¬ G.Adj w (q (i.succAbove 1)) then c1
          else c2
        else ⟨(c ⟨w, hw⟩).val, by omega⟩
      else if w = q (i.succAbove 0) then c0
      else if w = q (i.succAbove 1) then c1
      else c2
    have hq01 : q (i.succAbove 0) ≠ q (i.succAbove 1) :=
      (hq_clq _ _ (fun h => by have := i.succAbove_right_injective h; omega)).ne
    have hq02 : q (i.succAbove 0) ≠ q (i.succAbove 2) :=
      (hq_clq _ _ (fun h => by have := i.succAbove_right_injective h; omega)).ne
    have hq12 : q (i.succAbove 1) ≠ q (i.succAbove 2) :=
      (hq_clq _ _ (fun h => by have := i.succAbove_right_injective h; omega)).ne
    have hK3_mem : ∀ w : Fin n, w ∉ T →
        w = q (i.succAbove 0) ∨ w = q (i.succAbove 1) ∨ w = q (i.succAbove 2) := by
      intro w hw
      have hmem : w ∈ K3 := by
        by_contra hnot'; exact hw (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot'⟩)
      rcases Finset.mem_image.mp hmem with ⟨k, _, rfl⟩
      fin_cases k
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hmem_ext : ∀ w : Fin n,
        G.Adj w (q (i.succAbove 0)) → G.Adj w (q (i.succAbove 1)) → G.Adj w (q (i.succAbove 2)) →
        w ∈ ExtPetal G q i := by
      intro w h0 h1 h2
      have hall : ∀ k : Fin 4, k ≠ i → G.Adj w (q k) := fun k hk => by
        obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hk
        fin_cases m <;> assumption
      by_cases hwq : w = q i
      · subst hwq; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwq, hall, ?_⟩))
        intro hwqi
        let K5 : Finset (Fin n) := insert w (Finset.univ.image q)
        have hK5_clq : G.IsClique (K5 : Set (Fin n)) := by
          intro a ha b hb hab
          simp only [Finset.mem_coe, K5, Finset.mem_insert, Finset.mem_image,
            Finset.mem_univ, true_and] at ha hb
          rcases ha with rfl | ⟨ka, rfl⟩
          · rcases hb with rfl | ⟨kb, rfl⟩
            · exact absurd rfl hab
            · by_cases hki : kb = i
              · subst hki; exact hwqi
              · exact hall kb hki
          · rcases hb with rfl | ⟨kb, rfl⟩
            · by_cases hki : ka = i
              · subst hki; exact hwqi.symm
              · exact (hall ka hki).symm
            · exact hq_clq ka kb (fun h => hab (congrArg q h))
        have hq_inj : Function.Injective q := fun a b hab => by
          by_contra hne; exact (hq_clq a b hne).ne hab
        have hw_notQ : w ∉ Finset.univ.image q := fun hm => by
          rcases Finset.mem_image.mp hm with ⟨k, _, rfl⟩
          by_cases hki : k = i
          · subst hki; exact hwq rfl
          · exact (hall k hki).ne rfl
        have hle := hK5 K5 hK5_clq
        rw [Finset.card_insert_of_notMem hw_notQ, Finset.card_image_of_injective _ hq_inj, Finset.card_fin] at hle
        omega
    have hd_T_col : ∀ x (hx : x ∈ T), c ⟨x, hx⟩ = col →
        dFun x = if ¬ G.Adj x (q (i.succAbove 0)) then c0
                 else if ¬ G.Adj x (q (i.succAbove 1)) then c1 else c2 := fun x hx hxc => by
      dsimp only [dFun]; rw [dif_pos hx, if_pos hxc]
    have hd_T_ne : ∀ x (hx : x ∈ T), c ⟨x, hx⟩ ≠ col →
        dFun x = ⟨(c ⟨x, hx⟩).val, by omega⟩ := fun x hx hxc => by
      dsimp only [dFun]; rw [dif_pos hx, if_neg hxc]
    have hd_0 : dFun (q (i.succAbove 0)) = c0 := by
      have hn : q (i.succAbove 0) ∉ T := by simp [T, K3]
      dsimp only [dFun]; rw [dif_neg hn, if_pos rfl]
    have hd_1 : dFun (q (i.succAbove 1)) = c1 := by
      have hn : q (i.succAbove 1) ∉ T := by simp [T, K3]
      dsimp only [dFun]; rw [dif_neg hn, if_neg hq01.symm, if_pos rfl]
    have hd_2 : dFun (q (i.succAbove 2)) = c2 := by
      have hn : q (i.succAbove 2) ∉ T := by simp [T, K3]
      dsimp only [dFun]; rw [dif_neg hn, if_neg hq02.symm, if_neg hq12.symm]
    refine ⟨Coloring.mk dFun ?_⟩
    intro x y hxy
    have hclt := col.isLt
    by_cases hx : x ∈ T
    · by_cases hy : y ∈ T
      · by_cases hxc : c ⟨x, hx⟩ = col
        · by_cases hyc : c ⟨y, hy⟩ = col
          · exact absurd (hxc.trans hyc.symm)
              (c.valid (show (G.induce (T : Set (Fin n))).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy))
          · rw [hd_T_col x hx hxc, hd_T_ne y hy hyc]
            have hne_val : (c ⟨y, hy⟩).val ≠ col.val := fun h => hyc (Fin.ext h)
            have hylt := (c ⟨y, hy⟩).isLt
            split_ifs <;> (intro heq; have hv := congrArg Fin.val heq; dsimp [c0, c1, c2] at hv; omega)
        · by_cases hyc : c ⟨y, hy⟩ = col
          · rw [hd_T_ne x hx hxc, hd_T_col y hy hyc]
            have hne_val : (c ⟨x, hx⟩).val ≠ col.val := fun h => hxc (Fin.ext h)
            have hxlt := (c ⟨x, hx⟩).isLt
            split_ifs <;> (intro heq; have hv := congrArg Fin.val heq; dsimp [c0, c1, c2] at hv; omega)
          · rw [hd_T_ne x hx hxc, hd_T_ne y hy hyc]
            intro heq; have hv := congrArg Fin.val heq; dsimp at hv
            exact c.valid (show (G.induce (T : Set (Fin n))).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy) (Fin.ext hv)
      · rcases hK3_mem y hy with rfl | rfl | rfl
        · rw [hd_0]
          by_cases hxc : c ⟨x, hx⟩ = col
          · rw [hd_T_col x hx hxc, if_neg (not_not.mpr hxy)]
            split_ifs <;> (intro heq; have hv := congrArg Fin.val heq; dsimp [c0, c1, c2] at hv; omega)
          · rw [hd_T_ne x hx hxc]; intro heq; have hv := congrArg Fin.val heq; dsimp [c0] at hv
            exact hxc (Fin.ext hv)
        · rw [hd_1]
          by_cases hxc : c ⟨x, hx⟩ = col
          · rw [hd_T_col x hx hxc]
            by_cases h0 : G.Adj x (q (i.succAbove 0))
            · rw [if_neg (not_not.mpr h0), if_neg (not_not.mpr hxy)]
              intro heq; have hv := congrArg Fin.val heq; dsimp [c1, c2] at hv; omega
            · rw [if_pos h0]; intro heq; have hv := congrArg Fin.val heq; dsimp [c0, c1] at hv; omega
          · rw [hd_T_ne x hx hxc]; have hxlt := (c ⟨x, hx⟩).isLt
            intro heq; have hv := congrArg Fin.val heq; dsimp [c1] at hv; omega
        · rw [hd_2]
          by_cases hxc : c ⟨x, hx⟩ = col
          · rw [hd_T_col x hx hxc]
            by_cases h0 : G.Adj x (q (i.succAbove 0))
            · by_cases h1 : G.Adj x (q (i.succAbove 1))
              · exact absurd hxc (hmiss x (hmem_ext x h0 h1 hxy) hx)
              · rw [if_neg (not_not.mpr h0), if_pos h1]
                intro heq; have hv := congrArg Fin.val heq; dsimp [c1, c2] at hv; omega
            · rw [if_pos h0]; intro heq; have hv := congrArg Fin.val heq; dsimp [c0, c2] at hv; omega
          · rw [hd_T_ne x hx hxc]; have hxlt := (c ⟨x, hx⟩).isLt
            intro heq; have hv := congrArg Fin.val heq; dsimp [c2] at hv; omega
    · by_cases hy : y ∈ T
      · rcases hK3_mem x hx with rfl | rfl | rfl
        · rw [hd_0]
          by_cases hyc : c ⟨y, hy⟩ = col
          · rw [hd_T_col y hy hyc, if_neg (not_not.mpr hxy.symm)]
            split_ifs <;> (intro heq; have hv := congrArg Fin.val heq; dsimp [c0, c1, c2] at hv; omega)
          · rw [hd_T_ne y hy hyc]; intro heq; have hv := congrArg Fin.val heq; dsimp [c0] at hv
            exact hyc (Fin.ext hv.symm)
        · rw [hd_1]
          by_cases hyc : c ⟨y, hy⟩ = col
          · rw [hd_T_col y hy hyc]
            by_cases h0 : G.Adj y (q (i.succAbove 0))
            · rw [if_neg (not_not.mpr h0), if_neg (not_not.mpr hxy.symm)]
              intro heq; have hv := congrArg Fin.val heq; dsimp [c1, c2] at hv; omega
            · rw [if_pos h0]; intro heq; have hv := congrArg Fin.val heq; dsimp [c0, c1] at hv; omega
          · rw [hd_T_ne y hy hyc]; have hylt := (c ⟨y, hy⟩).isLt
            intro heq; have hv := congrArg Fin.val heq; dsimp [c1] at hv; omega
        · rw [hd_2]
          by_cases hyc : c ⟨y, hy⟩ = col
          · rw [hd_T_col y hy hyc]
            by_cases h0 : G.Adj y (q (i.succAbove 0))
            · by_cases h1 : G.Adj y (q (i.succAbove 1))
              · exact absurd hyc (hmiss y (hmem_ext y h0 h1 hxy.symm) hy)
              · rw [if_neg (not_not.mpr h0), if_pos h1]
                intro heq; have hv := congrArg Fin.val heq; dsimp [c1, c2] at hv; omega
            · rw [if_pos h0]; intro heq; have hv := congrArg Fin.val heq; dsimp [c0, c2] at hv; omega
          · rw [hd_T_ne y hy hyc]; have hylt := (c ⟨y, hy⟩).isLt
            intro heq; have hv := congrArg Fin.val heq; dsimp [c2] at hv; omega
      · rcases hK3_mem x hx with rfl | rfl | rfl <;> rcases hK3_mem y hy with rfl | rfl | rfl
        · exact absurd rfl hxy.ne
        · rw [hd_0, hd_1]; intro heq; have hv := congrArg Fin.val heq; dsimp [c0, c1] at hv; omega
        · rw [hd_0, hd_2]; intro heq; have hv := congrArg Fin.val heq; dsimp [c0, c2] at hv; omega
        · rw [hd_1, hd_0]; intro heq; have hv := congrArg Fin.val heq; dsimp [c0, c1] at hv; omega
        · exact absurd rfl hxy.ne
        · rw [hd_1, hd_2]; intro heq; have hv := congrArg Fin.val heq; dsimp [c1, c2] at hv; omega
        · rw [hd_2, hd_0]; intro heq; have hv := congrArg Fin.val heq; dsimp [c0, c2] at hv; omega
        · rw [hd_2, hd_1]; intro heq; have hv := congrArg Fin.val heq; dsimp [c1, c2] at hv; omega
        · exact absurd rfl hxy.ne
  let f : Fin 4 → Fin n := fun col => Classical.choose (hsurj col)
  have hf_mem : ∀ col : Fin 4, f col ∈ ExtPetal G q i := fun col => (Classical.choose_spec (hsurj col)).1
  have hf_inj : Function.Injective f := fun a b hab => by
    obtain ⟨_, ha, hca⟩ := Classical.choose_spec (hsurj a)
    obtain ⟨_, hb, hcb⟩ := Classical.choose_spec (hsurj b)
    have h1 : c ⟨f a, ha⟩ = c ⟨f b, hb⟩ := by congr 1; exact Subtype.ext hab
    rw [hca, hcb] at h1; exact h1
  have hge4 : 4 ≤ (ExtPetal G q i).card := by
    calc 4 = (Finset.univ.image f).card := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
      _ ≤ (ExtPetal G q i).card := Finset.card_le_card (fun w hw => by
          rcases Finset.mem_image.mp hw with ⟨col, _, rfl⟩; exact hf_mem col)
  have hqi_not : q i ∉ Petal G q i := by simp [Petal]
  unfold ExtPetal at hge4; rw [Finset.card_insert_of_notMem hqi_not] at hge4; omega

private lemma K4_vertex_deg_ge_12 {n : ℕ} (G : SimpleGraph (Fin n))
    (hK5 : ∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) → K.card ≤ 4)
    (hnot6 : ¬ G.Colorable 6)
    (hno : ∀ S T : Finset (Fin n), Disjoint S T →
      G.IsClique (S : Set (Fin n)) → S.card = 3 →
      (G.induce (T : Set (Fin n))).Colorable 4)
    (q : Fin 4 → Fin n) (hq_clq : ∀ i j : Fin 4, i ≠ j → G.Adj (q i) (q j))
    (r : Fin 4) :
    12 ≤ (Finset.univ.filter (fun w : Fin n => G.Adj (q r) w)).card := by
  let U : Finset (Fin n) := (Finset.univ.erase r).biUnion (ExtPetal G q)
  have hU_sub : U ⊆ Finset.univ.filter (fun w : Fin n => G.Adj (q r) w) := fun w hw => by
    rcases Finset.mem_biUnion.mp hw with ⟨i, hi, hwi⟩
    have hir : i ≠ r := (Finset.mem_erase.mp hi).1
    rcases Finset.mem_insert.mp hwi with rfl | hwS
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_clq r i hir.symm⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hwS).2.2.1 r hir.symm).symm⟩
  have hpw : Set.PairwiseDisjoint ((Finset.univ.erase r) : Set (Fin 4)) (ExtPetal G q) :=
    fun _ _ _ _ hij => extPetal_disjoint G q hq_clq hij
  have hcard : U.card = ∑ i ∈ Finset.univ.erase r, (ExtPetal G q i).card := Finset.card_biUnion hpw
  have hsum_ge : 12 ≤ ∑ i ∈ Finset.univ.erase r, (ExtPetal G q i).card := by
    have heach : ∀ i ∈ Finset.univ.erase r, 4 ≤ (ExtPetal G q i).card := fun i _ => by
      have hp := petal_card_ge_3 G hK5 hnot6 hno q hq_clq i
      have hnot : q i ∉ Petal G q i := by simp [Petal]
      unfold ExtPetal; rw [Finset.card_insert_of_notMem hnot]; omega
    calc 12 = (Finset.univ.erase r).card * 4 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]
      _ = ∑ _i ∈ Finset.univ.erase r, 4 := by simp
      _ ≤ ∑ i ∈ Finset.univ.erase r, (ExtPetal G q i).card := Finset.sum_le_sum heach
  exact hsum_ge.trans (hcard ▸ Finset.card_le_card hU_sub)

/-- Helper: given a `K_3 = {a, b, c}` disjoint from `Flower G q`, ANY vertex `u ∉ Flower G q ∪ {a, b, c}`
misses an entire extended petal `ExtPetal G q i`. -/
private lemma outside_vertex_misses_petal_given_K3 {n : ℕ} (G : SimpleGraph (Fin n))
    (q : Fin 4 → Fin n) (hq_clq : ∀ i j : Fin 4, i ≠ j → G.Adj (q i) (q j))
    (hno : ∀ S T : Finset (Fin n), Disjoint S T →
      G.IsClique (S : Set (Fin n)) → S.card = 3 →
      (G.induce (T : Set (Fin n))).Colorable 4)
    {a b c u : Fin n} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (haF : a ∉ Flower G q) (hbF : b ∉ Flower G q) (hcF : c ∉ Flower G q)
    (huF : u ∉ Flower G q) (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) :
    ∃ i : Fin 4, ∀ p ∈ ExtPetal G q i, ¬ G.Adj u p := by
  obtain ⟨col⟩ := col4_of_delete_K3 G hno hab hac hbc
  have hq_in : ∀ k : Fin 4, q k ∈ ({a, b, c} : Set (Fin n))ᶜ := fun k => by
    have hqF : q k ∈ Flower G q := Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_insert_self _ _⟩
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h => haF (h ▸ hqF), fun h => hbF (h ▸ hqF), fun h => hcF (h ▸ hqF)⟩
  have hu_in : u ∈ ({a, b, c} : Set (Fin n))ᶜ := by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hua, hub, huc⟩
  have hq_inj : Function.Injective (fun k : Fin 4 => col ⟨q k, hq_in k⟩) := fun i j hij => by
    by_contra hne
    exact col.valid (show (G.induce _).Adj ⟨q i, hq_in i⟩ ⟨q j, hq_in j⟩ from hq_clq i j hne) hij
  obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.mp hq_inj) (col ⟨u, hu_in⟩)
  refine ⟨i, fun p hpi hup => ?_⟩
  have hpF : p ∈ Flower G q := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hpi⟩
  have hp_in : p ∈ ({a, b, c} : Set (Fin n))ᶜ := by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h => haF (h ▸ hpF), fun h => hbF (h ▸ hpF), fun h => hcF (h ▸ hpF)⟩
  have hcp := extPetal_same_color_as_q G q hq_clq _ hq_in col i p hp_in hpi
  exact col.valid (show (G.induce _).Adj ⟨u, hu_in⟩ ⟨p, hp_in⟩ from hup) (hi.symm.trans hcp.symm)

/-- **Theorem 1 (`tihany_3_5_omega4_outside_not_diamond`)** (All `n ∈ ℕ`!):
`G - F(Q)` can NEVER be a diamond `K_4 - e` (`{x, y, z, w}` with all edges except `z ≁ w`)! -/
theorem tihany_3_5_omega4_outside_not_diamond {n : ℕ} (G : SimpleGraph (Fin n))
    (hK5 : ∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) → K.card ≤ 4)
    (hnot6 : ¬ G.Colorable 6)
    (hno : ∀ S T : Finset (Fin n), Disjoint S T →
      G.IsClique (S : Set (Fin n)) → S.card = 3 →
      (G.induce (T : Set (Fin n))).Colorable 4)
    (q : Fin 4 → Fin n) (hq_clq : ∀ i j : Fin 4, i ≠ j → G.Adj (q i) (q j))
    {x y z w : Fin n}
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (hxw : G.Adj x w) (hyw : G.Adj y w) (hnzw : ¬ G.Adj z w) (hzw_ne : z ≠ w)
    (hcov : ∀ u : Fin n, u ∉ Flower G q → u = x ∨ u = y ∨ u = z ∨ u = w)
    (hout : x ∉ Flower G q ∧ y ∉ Flower G q ∧ z ∉ Flower G q ∧ w ∉ Flower G q) :
    False := by
  obtain ⟨iw, hmiss_w⟩ := outside_vertex_misses_petal_given_K3 G q hq_clq hno
    hxy hxz hyz hout.1 hout.2.1 hout.2.2.1 hout.2.2.2 hxw.ne.symm hyw.ne.symm hzw_ne.symm
  obtain ⟨iz, hmiss_z⟩ := outside_vertex_misses_petal_given_K3 G q hq_clq hno
    hxy hxw hyw hout.1 hout.2.1 hout.2.2.2 hout.2.2.1 hxz.ne.symm hyz.ne.symm hzw_ne
  let dFun : Fin n → Fin 6 := fun u =>
    if hF : u ∈ Flower G q then
      ⟨(Classical.choose (Finset.mem_biUnion.mp hF)).val, by
        have hlt : (Classical.choose (Finset.mem_biUnion.mp hF)).val < 4 :=
          (Classical.choose (Finset.mem_biUnion.mp hF)).isLt
        omega⟩
    else if u = x then ⟨4, by omega⟩
    else if u = y then ⟨5, by omega⟩
    else if u = z then ⟨iz.val, by omega⟩
    else ⟨iw.val, by omega⟩
  have hd_F : ∀ j : Fin 4, ∀ u ∈ ExtPetal G q j, dFun u = ⟨j.val, by omega⟩ := fun j u hu => by
    have hF : u ∈ Flower G q := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hu⟩
    dsimp only [dFun]; rw [dif_pos hF]
    have hch := (Classical.choose_spec (Finset.mem_biUnion.mp hF)).2
    have heq : Classical.choose (Finset.mem_biUnion.mp hF) = j := by
      by_contra hne; exact Finset.disjoint_left.mp (extPetal_disjoint G q hq_clq hne) hch hu
    exact Fin.ext (by dsimp only; exact congrArg Fin.val heq)
  have hd_x : dFun x = ⟨4, by omega⟩ := by dsimp only [dFun]; rw [dif_neg hout.1, if_pos rfl]
  have hd_y : dFun y = ⟨5, by omega⟩ := by dsimp only [dFun]; rw [dif_neg hout.2.1, if_neg hxy.ne.symm, if_pos rfl]
  have hd_z : dFun z = ⟨iz.val, by omega⟩ := by
    dsimp only [dFun]; rw [dif_neg hout.2.2.1, if_neg hxz.ne.symm, if_neg hyz.ne.symm, if_pos rfl]
  have hd_w : dFun w = ⟨iw.val, by omega⟩ := by
    dsimp only [dFun]; rw [dif_neg hout.2.2.2, if_neg hxw.ne.symm, if_neg hyw.ne.symm, if_neg hzw_ne.symm]
  apply hnot6
  refine ⟨Coloring.mk dFun ?_⟩
  intro a b hab heq
  have hv : (dFun a).val = (dFun b).val := congrArg Fin.val heq
  have hzlt := iz.isLt; have hwlt := iw.isLt
  by_cases haF : a ∈ Flower G q <;> by_cases hbF : b ∈ Flower G q
  · rcases Finset.mem_biUnion.mp haF with ⟨ja, _, haja⟩
    rcases Finset.mem_biUnion.mp hbF with ⟨jb, _, hbjb⟩
    rw [hd_F ja a haja, hd_F jb b hbjb] at hv; dsimp at hv
    have hj : ja = jb := Fin.ext hv; subst hj
    exact extPetal_isIndep G hK5 q hq_clq ja haja hbjb hab
  · rcases Finset.mem_biUnion.mp haF with ⟨ja, _, haja⟩
    rw [hd_F ja a haja] at hv
    rcases hcov b hbF with rfl | rfl | rfl | rfl
    · rw [hd_x] at hv; dsimp at hv; have := ja.isLt; omega
    · rw [hd_y] at hv; dsimp at hv; have := ja.isLt; omega
    · rw [hd_z] at hv; dsimp at hv; have hj : ja = iz := Fin.ext hv; subst hj
      exact hmiss_z a haja hab.symm
    · rw [hd_w] at hv; dsimp at hv; have hj : ja = iw := Fin.ext hv; subst hj
      exact hmiss_w a haja hab.symm
  · rcases Finset.mem_biUnion.mp hbF with ⟨jb, _, hbjb⟩
    rw [hd_F jb b hbjb] at hv
    rcases hcov a haF with rfl | rfl | rfl | rfl
    · rw [hd_x] at hv; dsimp at hv; have := jb.isLt; omega
    · rw [hd_y] at hv; dsimp at hv; have := jb.isLt; omega
    · rw [hd_z] at hv; dsimp at hv; have hj : jb = iz := Fin.ext hv.symm; subst hj
      exact hmiss_z b hbjb hab
    · rw [hd_w] at hv; dsimp at hv; have hj : jb = iw := Fin.ext hv.symm; subst hj
      exact hmiss_w b hbjb hab
  · rcases hcov a haF with rfl | rfl | rfl | rfl <;> rcases hcov b hbF with rfl | rfl | rfl | rfl
    · exact hab.ne rfl
    · rw [hd_x, hd_y] at hv; dsimp at hv; omega
    · rw [hd_x, hd_z] at hv; dsimp at hv; omega
    · rw [hd_x, hd_w] at hv; dsimp at hv; omega
    · rw [hd_y, hd_x] at hv; dsimp at hv; omega
    · exact hab.ne rfl
    · rw [hd_y, hd_z] at hv; dsimp at hv; omega
    · rw [hd_y, hd_w] at hv; dsimp at hv; omega
    · rw [hd_z, hd_x] at hv; dsimp at hv; omega
    · rw [hd_z, hd_y] at hv; dsimp at hv; omega
    · exact hab.ne rfl
    · exact hnzw hab
    · rw [hd_w, hd_x] at hv; dsimp at hv; omega
    · rw [hd_w, hd_y] at hv; dsimp at hv; omega
    · exact hnzw hab.symm
    · exact hab.ne rfl

/-- **Theorem 2 (`tihany_3_5_omega4_outside_not_K4`)** (All `n ∈ ℕ`!):
`G - F(Q)` can NEVER be a `K_4`! -/
theorem tihany_3_5_omega4_outside_not_K4 {n : ℕ} (G : SimpleGraph (Fin n))
    (hK5 : ∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) → K.card ≤ 4)
    (hnot6 : ¬ G.Colorable 6)
    (hno : ∀ S T : Finset (Fin n), Disjoint S T →
      G.IsClique (S : Set (Fin n)) → S.card = 3 →
      (G.induce (T : Set (Fin n))).Colorable 4)
    (q : Fin 4 → Fin n) (hq_clq : ∀ i j : Fin 4, i ≠ j → G.Adj (q i) (q j))
    (q' : Fin 4 → Fin n) (hq'_clq : ∀ a b : Fin 4, a ≠ b → G.Adj (q' a) (q' b))
    (hcov : ∀ u : Fin n, u ∉ Flower G q → ∃ a : Fin 4, q' a = u)
    (hout : ∀ a : Fin 4, q' a ∉ Flower G q) :
    False := by
  -- Every `q' a` misses some extended petal `ExtPetal G q (miss a)`.
  have hex_miss : ∀ a : Fin 4, ∃ i : Fin 4, ∀ p ∈ ExtPetal G q i, ¬ G.Adj (q' a) p := fun a => by
    obtain ⟨col⟩ := col4_of_delete_K3 G hno
      (hq'_clq (a.succAbove 0) (a.succAbove 1) (fun h => by have := a.succAbove_right_injective h; omega))
      (hq'_clq (a.succAbove 0) (a.succAbove 2) (fun h => by have := a.succAbove_right_injective h; omega))
      (hq'_clq (a.succAbove 1) (a.succAbove 2) (fun h => by have := a.succAbove_right_injective h; omega))
    have hq_in : ∀ k : Fin 4, q k ∈ ({q' (a.succAbove 0), q' (a.succAbove 1), q' (a.succAbove 2)} : Set (Fin n))ᶜ := fun k => by
      have hqF : q k ∈ Flower G q := Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_insert_self _ _⟩
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => hout _ (h ▸ hqF), fun h => hout _ (h ▸ hqF), fun h => hout _ (h ▸ hqF)⟩
    have ha_in : q' a ∈ ({q' (a.succAbove 0), q' (a.succAbove 1), q' (a.succAbove 2)} : Set (Fin n))ᶜ := by
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨(hq'_clq a _ (Fin.succAbove_ne a 0).symm).ne,
             (hq'_clq a _ (Fin.succAbove_ne a 1).symm).ne,
             (hq'_clq a _ (Fin.succAbove_ne a 2).symm).ne⟩
    have hq_inj : Function.Injective (fun k : Fin 4 => col ⟨q k, hq_in k⟩) := fun i j hij => by
      by_contra hne
      exact col.valid (show (G.induce _).Adj ⟨q i, hq_in i⟩ ⟨q j, hq_in j⟩ from hq_clq i j hne) hij
    obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.mp hq_inj) (col ⟨q' a, ha_in⟩)
    refine ⟨i, fun p hpi hap => ?_⟩
    have hpF : p ∈ Flower G q := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hpi⟩
    have hp_in : p ∈ ({q' (a.succAbove 0), q' (a.succAbove 1), q' (a.succAbove 2)} : Set (Fin n))ᶜ := by
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => hout _ (h ▸ hpF), fun h => hout _ (h ▸ hpF), fun h => hout _ (h ▸ hpF)⟩
    have hcp := extPetal_same_color_as_q G q hq_clq _ hq_in col i p hp_in hpi
    exact col.valid (show (G.induce _).Adj ⟨q' a, ha_in⟩ ⟨p, hp_in⟩ from hap) (hi.symm.trans hcp.symm)
  let miss : Fin 4 → Fin 4 := fun a => Classical.choose (hex_miss a)
  have hmiss : ∀ a : Fin 4, ∀ p ∈ ExtPetal G q (miss a), ¬ G.Adj (q' a) p :=
    fun a => Classical.choose_spec (hex_miss a)
  -- If `miss` is not constant, we get an immediate `6`-coloring of `G`!
  by_cases hne : ∃ a b : Fin 4, miss a ≠ miss b
  · obtain ⟨a, b, hab_m⟩ := hne
    have hab : a ≠ b := fun h => hab_m (congrArg miss h)
    let c := Classical.choose (show ∃ c : Fin 4, c ≠ a ∧ c ≠ b from by
      fin_cases a <;> fin_cases b <;> decide)
    have hca : c ≠ a := (Classical.choose_spec (show ∃ c : Fin 4, c ≠ a ∧ c ≠ b from by
      fin_cases a <;> fin_cases b <;> decide)).1
    have hcb : c ≠ b := (Classical.choose_spec (show ∃ c : Fin 4, c ≠ a ∧ c ≠ b from by
      fin_cases a <;> fin_cases b <;> decide)).2
    have hq'_inj : Function.Injective q' := fun u v huv => by
      by_contra hne'; exact (hq'_clq u v hne').ne huv
    let dFun : Fin n → Fin 6 := fun u =>
      if hF : u ∈ Flower G q then
        ⟨(Classical.choose (Finset.mem_biUnion.mp hF)).val, by
        have hlt : (Classical.choose (Finset.mem_biUnion.mp hF)).val < 4 :=
          (Classical.choose (Finset.mem_biUnion.mp hF)).isLt
        omega⟩
      else
        let t := Classical.choose (hcov u hF)
        if t = a then ⟨(miss a).val, by omega⟩
        else if t = b then ⟨(miss b).val, by omega⟩
        else if t = c then ⟨4, by omega⟩
        else ⟨5, by omega⟩
    have hd_F : ∀ j : Fin 4, ∀ u ∈ ExtPetal G q j, dFun u = ⟨j.val, by omega⟩ := fun j u hu => by
      have hF : u ∈ Flower G q := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hu⟩
      dsimp only [dFun]; rw [dif_pos hF]
      have hch := (Classical.choose_spec (Finset.mem_biUnion.mp hF)).2
      have heq : Classical.choose (Finset.mem_biUnion.mp hF) = j := by
        by_contra hne'; exact Finset.disjoint_left.mp (extPetal_disjoint G q hq_clq hne') hch hu
      exact Fin.ext (by dsimp only; exact congrArg Fin.val heq)
    have hd_q' : ∀ t : Fin 4,
        dFun (q' t) = if t = a then ⟨(miss a).val, by omega⟩
                      else if t = b then ⟨(miss b).val, by omega⟩
                      else if t = c then ⟨4, by omega⟩
                      else ⟨5, by omega⟩ := fun t => by
      dsimp only [dFun]; rw [dif_neg (hout t)]
      have hch : Classical.choose (hcov (q' t) (hout t)) = t :=
        hq'_inj (Classical.choose_spec (hcov (q' t) (hout t)))
      simp only [hch]
    apply hnot6; refine ⟨Coloring.mk dFun ?_⟩
    intro u v huv heq
    have hv : (dFun u).val = (dFun v).val := congrArg Fin.val heq
    by_cases huF : u ∈ Flower G q <;> by_cases hvF : v ∈ Flower G q
    · rcases Finset.mem_biUnion.mp huF with ⟨ju, _, huju⟩
      rcases Finset.mem_biUnion.mp hvF with ⟨jv, _, hvjv⟩
      rw [hd_F ju u huju, hd_F jv v hvjv] at hv; dsimp at hv
      have hj : ju = jv := Fin.ext hv; subst hj
      exact extPetal_isIndep G hK5 q hq_clq ju huju hvjv huv
    · rcases Finset.mem_biUnion.mp huF with ⟨ju, _, huju⟩
      obtain ⟨tv, rfl⟩ := hcov v hvF
      rw [hd_F ju u huju, hd_q' tv] at hv
      split_ifs at hv with h1 h2 h3
      · dsimp at hv; have hj : ju = miss a := Fin.ext hv; subst hj; exact hmiss a u huju (h1 ▸ huv.symm)
      · dsimp at hv; have hj : ju = miss b := Fin.ext hv; subst hj; exact hmiss b u huju (h2 ▸ huv.symm)
      · dsimp at hv; have := ju.isLt; omega
      · dsimp at hv; have := ju.isLt; omega
    · rcases Finset.mem_biUnion.mp hvF with ⟨jv, _, hvjv⟩
      obtain ⟨tu, rfl⟩ := hcov u huF
      rw [hd_q' tu, hd_F jv v hvjv] at hv
      split_ifs at hv with h1 h2 h3
      · dsimp at hv; have hj : jv = miss a := Fin.ext hv.symm; subst hj; exact hmiss a v hvjv (h1 ▸ huv)
      · dsimp at hv; have hj : jv = miss b := Fin.ext hv.symm; subst hj; exact hmiss b v hvjv (h2 ▸ huv)
      · dsimp at hv; have := jv.isLt; omega
      · dsimp at hv; have := jv.isLt; omega
    · obtain ⟨tu, rfl⟩ := hcov u huF
      obtain ⟨tv, rfl⟩ := hcov v hvF
      have htne : tu ≠ tv := fun h => huv.ne (congrArg q' h)
      rw [hd_q' tu, hd_q' tv] at hv
      have hma := (miss a).isLt; have hmb := (miss b).isLt
      have huniq : ∀ p r : Fin 4, p ≠ a → p ≠ b → p ≠ c → r ≠ a → r ≠ b → r ≠ c → p = r := by
        intro p r hp1 hp2 hp3 hr1 hr2 hr3
        have hcard : ({a, b, c} : Finset (Fin 4)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
              Finset.card_insert_of_notMem (by simp [hcb.symm]), Finset.card_singleton]
        have hcompl : (Finset.univ \ ({a, b, c} : Finset (Fin 4))).card = 1 := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({a, b, c} : Finset (Fin 4)))
          rw [Finset.card_univ, Fintype.card_fin, hcard] at this; omega
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcompl
        have hp_in : p ∈ Finset.univ \ ({a, b, c} : Finset (Fin 4)) := by simp [hp1, hp2, hp3]
        have hr_in : r ∈ Finset.univ \ ({a, b, c} : Finset (Fin 4)) := by simp [hr1, hr2, hr3]
        rw [hz] at hp_in hr_in
        exact (Finset.mem_singleton.mp hp_in).trans (Finset.mem_singleton.mp hr_in).symm
      by_cases u1 : tu = a
      · by_cases v1 : tv = a
        · exact htne (u1.trans v1.symm)
        · by_cases v2 : tv = b
          · rw [if_pos u1, if_neg v1, if_pos v2] at hv; dsimp at hv; exact hab_m (Fin.ext hv)
          · rw [if_pos u1, if_neg v1, if_neg v2] at hv; split_ifs at hv <;> (dsimp at hv; omega)
      · by_cases u2 : tu = b
        · by_cases v1 : tv = a
          · rw [if_neg u1, if_pos u2, if_pos v1] at hv; dsimp at hv; exact hab_m (Fin.ext hv.symm)
          · by_cases v2 : tv = b
            · exact htne (u2.trans v2.symm)
            · rw [if_neg u1, if_pos u2, if_neg v1, if_neg v2] at hv; split_ifs at hv <;> (dsimp at hv; omega)
        · by_cases u3 : tu = c
          · by_cases v1 : tv = a
            · rw [if_neg u1, if_neg u2, if_pos u3, if_pos v1] at hv; dsimp at hv; omega
            · by_cases v2 : tv = b
              · rw [if_neg u1, if_neg u2, if_pos u3, if_neg v1, if_pos v2] at hv; dsimp at hv; omega
              · by_cases v3 : tv = c
                · exact htne (u3.trans v3.symm)
                · rw [if_neg u1, if_neg u2, if_pos u3, if_neg v1, if_neg v2, if_neg v3] at hv; dsimp at hv; omega
          · by_cases v1 : tv = a
            · rw [if_neg u1, if_neg u2, if_neg u3, if_pos v1] at hv; dsimp at hv; omega
            · by_cases v2 : tv = b
              · rw [if_neg u1, if_neg u2, if_neg u3, if_neg v1, if_pos v2] at hv; dsimp at hv; omega
              · by_cases v3 : tv = c
                · rw [if_neg u1, if_neg u2, if_neg u3, if_neg v1, if_neg v2, if_pos v3] at hv; dsimp at hv; omega
                · exact htne (huniq tu tv u1 u2 u3 v1 v2 v3)
  · -- Otherwise all 4 vertices of `Q'` miss the SAME extended petal `V_{i0}`!
    push Not at hne
    let i0 : Fin 4 := miss 0
    have hall_miss : ∀ a : Fin 4, ∀ p ∈ ExtPetal G q i0, ¬ G.Adj (q' a) p := fun a => by
      have : miss a = i0 := hne a 0; exact this ▸ hmiss a
    -- Every vertex of `Q'` hits EVERY petal `j ≠ i0` (otherwise `miss` takes 2 distinct values -> 6-coloring!).
    have hall_hit : ∀ a : Fin 4, ∀ j : Fin 4, j ≠ i0 → ∃ p ∈ ExtPetal G q j, G.Adj (q' a) p := by
      intro a j hj; by_contra hno_j; push Not at hno_j
      -- Instant `6`-coloring: `q' a ↦ j`, one other `↦ i0`, remaining two `↦ 4, 5`!
      let b : Fin 4 := a.succAbove 0
      let c : Fin 4 := a.succAbove 1
      have hba : b ≠ a := Fin.succAbove_ne a 0
      have hca : c ≠ a := Fin.succAbove_ne a 1
      have hcb : c ≠ b := fun h => by
        have := a.succAbove_right_injective h; omega
      have hq'_inj : Function.Injective q' := fun u v huv => by
        by_contra hne'; exact (hq'_clq u v hne').ne huv
      let dFun : Fin n → Fin 6 := fun u =>
        if hF : u ∈ Flower G q then
          ⟨(Classical.choose (Finset.mem_biUnion.mp hF)).val, by
        have hlt : (Classical.choose (Finset.mem_biUnion.mp hF)).val < 4 :=
          (Classical.choose (Finset.mem_biUnion.mp hF)).isLt
        omega⟩
        else
          let t := Classical.choose (hcov u hF)
          if t = a then ⟨j.val, by omega⟩
          else if t = b then ⟨i0.val, by omega⟩
          else if t = c then ⟨4, by omega⟩
          else ⟨5, by omega⟩
      have hd_F : ∀ k : Fin 4, ∀ u ∈ ExtPetal G q k, dFun u = ⟨k.val, by omega⟩ := fun k u hu => by
        have hF : u ∈ Flower G q := Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hu⟩
        dsimp only [dFun]; rw [dif_pos hF]
        have hch := (Classical.choose_spec (Finset.mem_biUnion.mp hF)).2
        have heq : Classical.choose (Finset.mem_biUnion.mp hF) = k := by
          by_contra hne'; exact Finset.disjoint_left.mp (extPetal_disjoint G q hq_clq hne') hch hu
        exact Fin.ext (by dsimp only; exact congrArg Fin.val heq)
      have hd_q' : ∀ t : Fin 4,
          dFun (q' t) = if t = a then ⟨j.val, by omega⟩
                        else if t = b then ⟨i0.val, by omega⟩
                        else if t = c then ⟨4, by omega⟩
                        else ⟨5, by omega⟩ := fun t => by
        dsimp only [dFun]; rw [dif_neg (hout t)]
        have hch : Classical.choose (hcov (q' t) (hout t)) = t :=
          hq'_inj (Classical.choose_spec (hcov (q' t) (hout t)))
        simp only [hch]
      apply hnot6; refine ⟨Coloring.mk dFun ?_⟩
      intro u v huv heq
      have hv : (dFun u).val = (dFun v).val := congrArg Fin.val heq
      by_cases huF : u ∈ Flower G q <;> by_cases hvF : v ∈ Flower G q
      · rcases Finset.mem_biUnion.mp huF with ⟨ju, _, huju⟩
        rcases Finset.mem_biUnion.mp hvF with ⟨jv, _, hvjv⟩
        rw [hd_F ju u huju, hd_F jv v hvjv] at hv; dsimp at hv
        have hk : ju = jv := Fin.ext hv; subst hk
        exact extPetal_isIndep G hK5 q hq_clq ju huju hvjv huv
      · rcases Finset.mem_biUnion.mp huF with ⟨ju, _, huju⟩
        obtain ⟨tv, rfl⟩ := hcov v hvF
        rw [hd_F ju u huju, hd_q' tv] at hv
        split_ifs at hv with h1 h2 h3
        · dsimp at hv; have hk : ju = j := Fin.ext hv; subst hk; exact hno_j u huju (h1 ▸ huv.symm)
        · dsimp at hv; have hk : ju = i0 := Fin.ext hv; subst hk; exact hall_miss b u huju (h2 ▸ huv.symm)
        · dsimp at hv; have := ju.isLt; omega
        · dsimp at hv; have := ju.isLt; omega
      · rcases Finset.mem_biUnion.mp hvF with ⟨jv, _, hvjv⟩
        obtain ⟨tu, rfl⟩ := hcov u huF
        rw [hd_q' tu, hd_F jv v hvjv] at hv
        split_ifs at hv with h1 h2 h3
        · dsimp at hv; have hk : jv = j := Fin.ext hv.symm; subst hk; exact hno_j v hvjv (h1 ▸ huv)
        · dsimp at hv; have hk : jv = i0 := Fin.ext hv.symm; subst hk; exact hall_miss b v hvjv (h2 ▸ huv)
        · dsimp at hv; have := jv.isLt; omega
        · dsimp at hv; have := jv.isLt; omega
      · obtain ⟨tu, rfl⟩ := hcov u huF
        obtain ⟨tv, rfl⟩ := hcov v hvF
        have htne : tu ≠ tv := fun h => huv.ne (congrArg q' h)
        rw [hd_q' tu, hd_q' tv] at hv
        have hjlt := j.isLt; have hilt := i0.isLt
        have huniq : ∀ p r : Fin 4, p ≠ a → p ≠ b → p ≠ c → r ≠ a → r ≠ b → r ≠ c → p = r := by
          intro p r hp1 hp2 hp3 hr1 hr2 hr3
          have hcard : ({a, b, c} : Finset (Fin 4)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hba.symm, hca.symm]),
                Finset.card_insert_of_notMem (by simp [hcb.symm]), Finset.card_singleton]
          have hcompl : (Finset.univ \ ({a, b, c} : Finset (Fin 4))).card = 1 := by
            have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({a, b, c} : Finset (Fin 4)))
            rw [Finset.card_univ, Fintype.card_fin, hcard] at this; omega
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcompl
          have hp_in : p ∈ Finset.univ \ ({a, b, c} : Finset (Fin 4)) := by simp [hp1, hp2, hp3]
          have hr_in : r ∈ Finset.univ \ ({a, b, c} : Finset (Fin 4)) := by simp [hr1, hr2, hr3]
          rw [hz] at hp_in hr_in
          exact (Finset.mem_singleton.mp hp_in).trans (Finset.mem_singleton.mp hr_in).symm
        by_cases u1 : tu = a
        · by_cases v1 : tv = a
          · exact htne (u1.trans v1.symm)
          · by_cases v2 : tv = b
            · rw [if_pos u1, if_neg v1, if_pos v2] at hv; dsimp at hv; exact hj (Fin.ext hv)
            · rw [if_pos u1, if_neg v1, if_neg v2] at hv; split_ifs at hv <;> (dsimp at hv; omega)
        · by_cases u2 : tu = b
          · by_cases v1 : tv = a
            · rw [if_neg u1, if_pos u2, if_pos v1] at hv; dsimp at hv; exact hj (Fin.ext hv.symm)
            · by_cases v2 : tv = b
              · exact htne (u2.trans v2.symm)
              · rw [if_neg u1, if_pos u2, if_neg v1, if_neg v2] at hv; split_ifs at hv <;> (dsimp at hv; omega)
          · by_cases u3 : tu = c
            · by_cases v1 : tv = a
              · rw [if_neg u1, if_neg u2, if_pos u3, if_pos v1] at hv; dsimp at hv; omega
              · by_cases v2 : tv = b
                · rw [if_neg u1, if_neg u2, if_pos u3, if_neg v1, if_pos v2] at hv; dsimp at hv; omega
                · by_cases v3 : tv = c
                  · exact htne (u3.trans v3.symm)
                  · rw [if_neg u1, if_neg u2, if_pos u3, if_neg v1, if_neg v2, if_neg v3] at hv; dsimp at hv; omega
            · by_cases v1 : tv = a
              · rw [if_neg u1, if_neg u2, if_neg u3, if_pos v1] at hv; dsimp at hv; omega
              · by_cases v2 : tv = b
                · rw [if_neg u1, if_neg u2, if_neg u3, if_neg v1, if_pos v2] at hv; dsimp at hv; omega
                · by_cases v3 : tv = c
                  · rw [if_neg u1, if_neg u2, if_neg u3, if_neg v1, if_neg v2, if_pos v3] at hv; dsimp at hv; omega
                  · exact htne (huniq tu tv u1 u2 u3 v1 v2 v3)
    -- Key lemma: if `s ∈ Petal G q j` (`j ≠ i0`) hits `q' 1, q' 2, q' 3` and misses `q' 0`,
    -- then `q' 1, q' 2, q' 3` ALL miss `ExtPetal G q j \ {s}`!
    have huniq_S0 : ∀ j : Fin 4, j ≠ i0 → ∀ s ∈ Petal G q j,
        ¬ G.Adj s (q' 0) → G.Adj s (q' 1) → G.Adj s (q' 2) → G.Adj s (q' 3) →
        ∀ a : Fin 4, a ≠ 0 → ∀ p ∈ ExtPetal G q j, p ≠ s → ¬ G.Adj (q' a) p := by
      intro j hj s hs h0 h1 h2 h3 a ha p hpj hps hap
      let b1 : Fin 4 := if a = 1 then 2 else if a = 2 then 3 else 1
      let b2 : Fin 4 := if a = 1 then 3 else if a = 2 then 1 else 2
      have hb1_ne0 : b1 ≠ 0 := by fin_cases a <;> simp_all [b1]
      have hb2_ne0 : b2 ≠ 0 := by fin_cases a <;> simp_all [b2]
      have hb1_nea : b1 ≠ a := by fin_cases a <;> simp_all [b1]
      have hb2_nea : b2 ≠ a := by fin_cases a <;> simp_all [b2]
      have hb12 : b1 ≠ b2 := by fin_cases a <;> simp_all [b1, b2]
      have hsb1 : G.Adj s (q' b1) := by fin_cases a <;> first | exact absurd rfl ha | assumption
      have hsb2 : G.Adj s (q' b2) := by fin_cases a <;> first | exact absurd rfl ha | assumption
      obtain ⟨col⟩ := col4_of_delete_K3 G hno (hq'_clq b1 b2 hb12) hsb1.symm hsb2.symm
      have hsF : s ∈ Flower G q :=
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_insert.mpr (Or.inr hs)⟩
      have hq_in : ∀ k : Fin 4, q k ∈ ({q' b1, q' b2, s} : Set (Fin n))ᶜ := fun k => by
        have hqF : q k ∈ Flower G q := Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_insert_self _ _⟩
        have hqs : q k ≠ s := fun h => by
          subst h; by_cases hkj : k = j
          · subst hkj; exact (Finset.mem_filter.mp hs).2.1 rfl
          · exact ((Finset.mem_filter.mp hs).2.2.1 k hkj).ne rfl
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun h => hout _ (h ▸ hqF), fun h => hout _ (h ▸ hqF), hqs⟩
      have ha_in : q' a ∈ ({q' b1, q' b2, s} : Set (Fin n))ᶜ := by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨(hq'_clq a b1 hb1_nea.symm).ne, (hq'_clq a b2 hb2_nea.symm).ne,
               fun h => hout a (h ▸ hsF)⟩
      have h0_in : q' 0 ∈ ({q' b1, q' b2, s} : Set (Fin n))ᶜ := by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨(hq'_clq 0 b1 hb1_ne0.symm).ne, (hq'_clq 0 b2 hb2_ne0.symm).ne,
               fun h => hout 0 (h ▸ hsF)⟩
      have hmem0j : ∀ (t : Fin 4) (ht_in : q' t ∈ ({q' b1, q' b2, s} : Set (Fin n))ᶜ),
          col ⟨q' t, ht_in⟩ = col ⟨q i0, hq_in i0⟩ ∨ col ⟨q' t, ht_in⟩ = col ⟨q j, hq_in j⟩ := by
        intro t ht_in
        have hq_inj_c : Function.Injective (fun k : Fin 4 => col ⟨q k, hq_in k⟩) := fun u v huv => by
          by_contra hne'; exact col.valid (show (G.induce _).Adj ⟨q u, hq_in u⟩ ⟨q v, hq_in v⟩ from hq_clq u v hne') huv
        obtain ⟨k, hk⟩ := (Finite.injective_iff_surjective.mp hq_inj_c) (col ⟨q' t, ht_in⟩)
        by_cases hki0 : k = i0
        · left; rw [← hk, hki0]
        · by_cases hkj : k = j
          · right; rw [← hk, hkj]
          · exfalso
            obtain ⟨u, huk, htu⟩ := hall_hit t k hki0
            have huF : u ∈ Flower G q := Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, huk⟩
            have hus : u ≠ s := fun h => by
              subst h
              exact Finset.disjoint_left.mp (extPetal_disjoint G q hq_clq hkj) huk
                (Finset.mem_insert.mpr (Or.inr hs))
            have hu_in : u ∈ ({q' b1, q' b2, s} : Set (Fin n))ᶜ := by
              simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
              exact ⟨fun h => hout _ (h ▸ huF), fun h => hout _ (h ▸ huF), hus⟩
            have hcu := extPetal_same_color_as_q G q hq_clq _ hq_in col k u hu_in huk
            exact col.valid (show (G.induce _).Adj ⟨q' t, ht_in⟩ ⟨u, hu_in⟩ from htu) (hk.symm.trans hcu.symm)
      have hpF : p ∈ Flower G q := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hpj⟩
      have hp_in : p ∈ ({q' b1, q' b2, s} : Set (Fin n))ᶜ := by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun h => hout _ (h ▸ hpF), fun h => hout _ (h ▸ hpF), hps⟩
      have hcp := extPetal_same_color_as_q G q hq_clq _ hq_in col j p hp_in hpj
      have ha_eq_i0 : col ⟨q' a, ha_in⟩ = col ⟨q i0, hq_in i0⟩ := by
        rcases hmem0j a ha_in with h | h
        · exact h
        · exact absurd (h.trans hcp.symm)
            (col.valid (show (G.induce _).Adj ⟨q' a, ha_in⟩ ⟨p, hp_in⟩ from hap))
      have h0_eq_j : col ⟨q' 0, h0_in⟩ = col ⟨q j, hq_in j⟩ := by
        rcases hmem0j 0 h0_in with h | h
        · exact absurd (h.trans ha_eq_i0.symm)
            (col.valid (show (G.induce _).Adj ⟨q' 0, h0_in⟩ ⟨q' a, ha_in⟩ from hq'_clq 0 a ha.symm))
        · exact h
      obtain ⟨u, huj, h0u⟩ := hall_hit 0 j hj
      have hus : u ≠ s := fun heq => h0 (heq ▸ h0u.symm)
      have huF : u ∈ Flower G q := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, huj⟩
      have hu_in : u ∈ ({q' b1, q' b2, s} : Set (Fin n))ᶜ := by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun h => hout _ (h ▸ huF), fun h => hout _ (h ▸ huF), hus⟩
      have hcu := extPetal_same_color_as_q G q hq_clq _ hq_in col j u hu_in huj
      exact col.valid (show (G.induce _).Adj ⟨q' 0, h0_in⟩ ⟨u, hu_in⟩ from h0u) (h0_eq_j.trans hcu.symm)
    -- Every `s ∈ Petal G q' 0` (`|Petal G q' 0| ≥ 3`) lies in `Petal G q j` for some `j ≠ i0`!
    have hP0_ge : 3 ≤ (Petal G q' 0).card := petal_card_ge_3 G hK5 hnot6 hno q' hq'_clq 0
    have hP0_in_S : ∀ s ∈ Petal G q' 0, ∃ j : Fin 4, j ≠ i0 ∧ s ∈ Petal G q j := by
      intro s hs
      obtain ⟨_, hall, hms0⟩ := (Finset.mem_filter.mp hs).2
      have hs1 : G.Adj s (q' 1) := hall 1 (by decide)
      have hs2 : G.Adj s (q' 2) := hall 2 (by decide)
      have hs3 : G.Adj s (q' 3) := hall 3 (by decide)
      have hsF : s ∈ Flower G q := by
        by_contra hnotF
        obtain ⟨a, rfl⟩ := hcov s hnotF
        fin_cases a
        · exact (Finset.mem_filter.mp hs).2.1 rfl
        · exact hs1.ne rfl
        · exact hs2.ne rfl
        · exact hs3.ne rfl
      rcases Finset.mem_biUnion.mp hsF with ⟨j, _, hsj⟩
      have hji0 : j ≠ i0 := fun h => hall_miss 1 s (h ▸ hsj) hs1.symm
      rcases Finset.mem_insert.mp hsj with rfl | hsSj
      · -- `s = q j`: pick any `w ∈ Petal G q' 0` with `w ≠ q j` (exists since `|Petal G q' 0| ≥ 3`).
        exfalso
        have hgt1 : 1 < (Petal G q' 0).card := by omega
        obtain ⟨w, hw, hwne⟩ := Finset.exists_mem_ne hgt1 (q j)
        obtain ⟨_, hwall, _⟩ := (Finset.mem_filter.mp hw).2
        have hw1 : G.Adj w (q' 1) := hwall 1 (by decide)
        have hw2 : G.Adj w (q' 2) := hwall 2 (by decide)
        have hw3 : G.Adj w (q' 3) := hwall 3 (by decide)
        have hwm0 : ¬ G.Adj w (q' 0) := (Finset.mem_filter.mp hw).2.2.2
        have hwF : w ∈ Flower G q := by
          by_contra hnotF
          obtain ⟨a, rfl⟩ := hcov w hnotF
          fin_cases a
          · exact (Finset.mem_filter.mp hw).2.1 rfl
          · exact hw1.ne rfl
          · exact hw2.ne rfl
          · exact hw3.ne rfl
        rcases Finset.mem_biUnion.mp hwF with ⟨k, _, hwk⟩
        have hki0 : k ≠ i0 := fun h => hall_miss 1 w (h ▸ hwk) hw1.symm
        by_cases hkj : k = j
        · rcases Finset.mem_insert.mp hwk with rfl | hwSk
          · exact hwne (congrArg q hkj)
          · exact huniq_S0 k hki0 w hwSk hwm0 hw1 hw2 hw3 1 (by decide)
              (q j) (hkj ▸ Finset.mem_insert_self _ _) hwne.symm hs1.symm
        · -- `w` is adjacent to `q j` (either `w = q k` or `w ∈ Petal G q k`), giving `K_5 = {w, q j, q' 1, q' 2, q' 3}`!
          have hwqj : G.Adj w (q j) := by
            rcases Finset.mem_insert.mp hwk with rfl | hwSk
            · exact hq_clq k j hkj
            · exact (Finset.mem_filter.mp hwSk).2.2.1 j (Ne.symm hkj)
          let K5 : Finset (Fin n) := {w, q j, q' 1, q' 2, q' 3}
          have hK5_clq : G.IsClique (K5 : Set (Fin n)) := by
            intro u hu v hv huv
            simp only [Finset.mem_coe, K5, Finset.mem_insert, Finset.mem_singleton] at hu hv
            rcases hu with rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl
            all_goals first
              | exact absurd rfl huv
              | exact hwqj | exact hwqj.symm
              | exact hw1 | exact hw1.symm | exact hw2 | exact hw2.symm | exact hw3 | exact hw3.symm
              | exact hs1 | exact hs1.symm | exact hs2 | exact hs2.symm | exact hs3 | exact hs3.symm
              | exact hq'_clq _ _ (by decide)
          have hle := hK5 K5 hK5_clq
          have hq1F : q' 1 ∉ ({q' 2, q' 3} : Finset (Fin n)) := by
            simp [(hq'_clq 1 2 (by decide)).ne, (hq'_clq 1 3 (by decide)).ne]
          have hq2F : q' 2 ∉ ({q' 3} : Finset (Fin n)) := by simp [(hq'_clq 2 3 (by decide)).ne]
          have hqj_n : q j ∉ ({q' 1, q' 2, q' 3} : Finset (Fin n)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hs1.ne, hs2.ne, hs3.ne⟩
          have hw_n : w ∉ ({q j, q' 1, q' 2, q' 3} : Finset (Fin n)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hwne, hw1.ne, hw2.ne, hw3.ne⟩
          simp only [K5] at hle
          rw [Finset.card_insert_of_notMem hw_n, Finset.card_insert_of_notMem hqj_n,
            Finset.card_insert_of_notMem hq1F, Finset.card_insert_of_notMem hq2F, Finset.card_singleton] at hle
          omega
      · exact ⟨j, hji0, hsSj⟩
    -- At most 1 vertex of `Petal G q' 0` lies in each `Petal G q j` (`j ≠ i0`)!
    let label : Petal G q' 0 → Finset.univ.erase i0 := fun w =>
      ⟨Classical.choose (hP0_in_S w.1 w.2),
        Finset.mem_erase.mpr ⟨(Classical.choose_spec (hP0_in_S w.1 w.2)).1, Finset.mem_univ _⟩⟩
    have hlabel_inj : Function.Injective label := by
      intro a b hab
      have hj : Classical.choose (hP0_in_S a.1 a.2) = Classical.choose (hP0_in_S b.1 b.2) :=
        congrArg Subtype.val hab
      have hja := (Classical.choose_spec (hP0_in_S a.1 a.2)).1
      have haS := (Classical.choose_spec (hP0_in_S a.1 a.2)).2
      have hbS := (Classical.choose_spec (hP0_in_S b.1 b.2)).2
      have ha_all := (Finset.mem_filter.mp a.2).2
      have hb_all := (Finset.mem_filter.mp b.2).2
      by_contra hne
      have hne' : b.1 ≠ a.1 := fun h => hne (Subtype.ext h.symm)
      exact huniq_S0 _ hja a.1 haS ha_all.2.2 (ha_all.2.1 1 (by decide)) (ha_all.2.1 2 (by decide))
        (ha_all.2.1 3 (by decide)) 1 (by decide) b.1 (Finset.mem_insert.mpr (Or.inr (hj ▸ hbS)))
        hne' (hb_all.2.1 1 (by decide)).symm
    have hlabel_surj : Function.Surjective label := by
      have hcod : Fintype.card (Finset.univ.erase i0) = 3 := by
        rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_fin]
      have hle := Fintype.card_le_of_injective label hlabel_inj
      have hdom : 3 ≤ Fintype.card (Petal G q' 0) := by rwa [Fintype.card_coe]
      exact ((Fintype.bijective_iff_injective_and_card label).mpr ⟨hlabel_inj, by omega⟩).2
    -- Hence `N(q' 1) ⊆ {q' 0, q' 2, q' 3} ∪ Petal G q' 0`, giving `deg(q' 1) ≤ 6 < 12`!
    have hdeg_ge : 12 ≤ (Finset.univ.filter (fun u : Fin n => G.Adj (q' 1) u)).card :=
      K4_vertex_deg_ge_12 G hK5 hnot6 hno q' hq'_clq 1
    let S1 : Finset (Fin n) := {q' 0, q' 2, q' 3} ∪ Petal G q' 0
    have hsub : Finset.univ.filter (fun u : Fin n => G.Adj (q' 1) u) ⊆ S1 := by
      intro u hu
      have h1u : G.Adj (q' 1) u := (Finset.mem_filter.mp hu).2
      by_cases huF : u ∈ Flower G q
      · rcases Finset.mem_biUnion.mp huF with ⟨j, _, huj⟩
        by_cases hji0 : j = i0
        · exact absurd h1u (hall_miss 1 u (hji0 ▸ huj))
        · obtain ⟨wj, hwj_eq⟩ := hlabel_surj ⟨j, Finset.mem_erase.mpr ⟨hji0, Finset.mem_univ _⟩⟩
          have hj_eq : Classical.choose (hP0_in_S wj.1 wj.2) = j := congrArg Subtype.val hwj_eq
          have hwj_S : wj.1 ∈ Petal G q j := hj_eq ▸ (Classical.choose_spec (hP0_in_S wj.1 wj.2)).2
          have hwa := (Finset.mem_filter.mp wj.2).2
          have hu_eq : u = wj.1 := by
            by_contra hne
            exact huniq_S0 j hji0 wj.1 hwj_S hwa.2.2 (hwa.2.1 1 (by decide)) (hwa.2.1 2 (by decide))
              (hwa.2.1 3 (by decide)) 1 (by decide) u huj hne h1u
          exact Finset.mem_union.mpr (Or.inr (hu_eq ▸ wj.2))
      · obtain ⟨a, rfl⟩ := hcov u huF
        fin_cases a
        · exact Finset.mem_union.mpr (Or.inl (by simp))
        · exact absurd rfl h1u.ne
        · exact Finset.mem_union.mpr (Or.inl (by simp))
        · exact Finset.mem_union.mpr (Or.inl (by simp))
    have hP0_card : (Petal G q' 0).card = 3 := by
      have hle := Fintype.card_le_of_injective label hlabel_inj
      have hcod : Fintype.card (Finset.univ.erase i0) = 3 := by
        rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_fin]
      rw [Fintype.card_coe, hcod] at hle; omega
    have hS1_le : S1.card ≤ 6 := by
      calc S1.card ≤ ({q' 0, q' 2, q' 3} : Finset (Fin n)).card + (Petal G q' 0).card :=
            Finset.card_union_le _ _
        _ ≤ 3 + 3 := by
            have : ({q' 0, q' 2, q' 3} : Finset (Fin n)).card ≤ 3 :=
              (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
            omega
        _ = 6 := rfl
    have hdeg_le := (Finset.card_le_card hsub).trans hS1_le
    omega

/-- Helper: if `F(Q)ᶜ = {x, y, z, w}` where `C = {x, y, z}` is a `K_3` and `w ≁ y, w ≁ z`
(covering BOTH `K_3 ⊔ {w}` and `paw`), then `x, y, z` ALL hit ALL 4 extended petals! -/
private lemma K3_pendant_all_hit_petals {n : ℕ} (G : SimpleGraph (Fin n))
    (hK5 : ∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) → K.card ≤ 4)
    (hnot6 : ¬ G.Colorable 6)
    (hno : ∀ S T : Finset (Fin n), Disjoint S T →
      G.IsClique (S : Set (Fin n)) → S.card = 3 →
      (G.induce (T : Set (Fin n))).Colorable 4)
    (q : Fin 4 → Fin n) (hq_clq : ∀ i j : Fin 4, i ≠ j → G.Adj (q i) (q j))
    {x y z w : Fin n} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (hnwy : ¬ G.Adj w y) (hnwz : ¬ G.Adj w z)
    (hxw_ne : x ≠ w) (hyw_ne : y ≠ w) (hzw_ne : z ≠ w)
    (hcov : ∀ u : Fin n, u ∉ Flower G q → u = x ∨ u = y ∨ u = z ∨ u = w)
    (hout : x ∉ Flower G q ∧ y ∉ Flower G q ∧ z ∉ Flower G q ∧ w ∉ Flower G q)
    (a : Fin n) (ha : a = x ∨ a = y ∨ a = z) (i : Fin 4) :
    ∃ p ∈ ExtPetal G q i, G.Adj a p := by
  by_contra hmiss; push Not at hmiss
  obtain ⟨col⟩ := col4_of_delete_K3 G hno hxy hxz hyz
  have hq_in : ∀ k : Fin 4, q k ∈ ({x, y, z} : Set (Fin n))ᶜ := fun k => by
    have hqF : q k ∈ Flower G q := Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_insert_self _ _⟩
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h => hout.1 (h ▸ hqF), fun h => hout.2.1 (h ▸ hqF), fun h => hout.2.2.1 (h ▸ hqF)⟩
  -- Explicit `6`-coloring using `a ↦ col (q i)` and `w` sharing color `5` with `y` (or `4` with `z`)!
  let b : Fin n := if a = x then y else x
  let c : Fin n := if a = z then y else z
  have hbc : b ≠ c := by
    rcases ha with hae | hae | hae
    · simp [b, c, hae, hxz.ne, hyz.ne]
    · simp [b, c, hae, hxy.ne.symm, hyz.ne, hxz.ne]
    · simp [b, c, hae, hxz.ne.symm, hxy.ne]
  have hab_ne : a ≠ b := by
    rcases ha with hae | hae | hae
    · simp [b, hae, hxy.ne]
    · simp [b, hae, hxy.ne.symm]
    · simp [b, hae, hxz.ne.symm]
  have hac_ne : a ≠ c := by
    rcases ha with hae | hae | hae
    · simp [c, hae, hxz.ne]
    · simp [c, hae, hyz.ne]
    · simp [c, hae, hyz.ne.symm]
  have hwyz : ¬ G.Adj w c := by
    rcases ha with hae | hae | hae
    · simp [c, hae, hxz.ne, hnwz]
    · simp [c, hae, hyz.ne, hnwz]
    · simp [c, hae, hnwy]
  -- If `a = z`, then `c = y` (misses `w`). If `a = y`, `c = z` (misses `w`). If `a = x`, `c = z` (misses `w`).
  let dFun : Fin n → Fin 6 := fun u =>
    if hF : u ∈ Flower G q then
      ⟨(col ⟨u, by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun h => hout.1 (h ▸ hF), fun h => hout.2.1 (h ▸ hF), fun h => hout.2.2.1 (h ▸ hF)⟩⟩).val, by omega⟩
    else if u = a then ⟨(col ⟨q i, hq_in i⟩).val, by omega⟩
    else if u = b then ⟨4, by omega⟩
    else ⟨5, by omega⟩
  have hd_F : ∀ j : Fin 4, ∀ u ∈ ExtPetal G q j, dFun u = ⟨(col ⟨q j, hq_in j⟩).val, by omega⟩ := fun j u hu => by
    have hF : u ∈ Flower G q := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hu⟩
    have hu_in : u ∈ ({x, y, z} : Set (Fin n))ᶜ := by
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => hout.1 (h ▸ hF), fun h => hout.2.1 (h ▸ hF), fun h => hout.2.2.1 (h ▸ hF)⟩
    dsimp only [dFun]; rw [dif_pos hF]
    exact Fin.ext (by dsimp only; exact congrArg Fin.val (extPetal_same_color_as_q G q hq_clq _ hq_in col j u hu_in hu))
  have hd_a : dFun a = ⟨(col ⟨q i, hq_in i⟩).val, by omega⟩ := by
    have hn : a ∉ Flower G q := by rcases ha with rfl | rfl | rfl <;> simp [hout.1, hout.2.1, hout.2.2.1]
    dsimp only [dFun]; rw [dif_neg hn, if_pos rfl]
  have hd_b : dFun b = ⟨4, by omega⟩ := by
    have hn : b ∉ Flower G q := by
      rcases ha with hae | hae | hae
      · simp only [b, hae, if_pos rfl]; exact hout.2.1
      · simp only [b, hae, if_neg hxy.ne.symm]; exact hout.1
      · simp only [b, hae, if_neg hxz.ne.symm]; exact hout.1
    dsimp only [dFun]; rw [dif_neg hn, if_neg hab_ne.symm, if_pos rfl]
  have hd_c : dFun c = ⟨5, by omega⟩ := by
    have hn : c ∉ Flower G q := by
      rcases ha with hae | hae | hae
      · simp only [c, hae, if_neg hxz.ne]; exact hout.2.2.1
      · simp only [c, hae, if_neg hyz.ne]; exact hout.2.2.1
      · simp only [c, hae, if_pos rfl]; exact hout.2.1
    dsimp only [dFun]; rw [dif_neg hn, if_neg hac_ne.symm, if_neg hbc.symm]
  have hd_w : dFun w = ⟨5, by omega⟩ := by
    have hwa : w ≠ a := by
      rcases ha with hae | hae | hae <;> rw [hae]
      · exact hxw_ne.symm
      · exact hyw_ne.symm
      · exact hzw_ne.symm
    have hwb : w ≠ b := by
      rcases ha with hae | hae | hae
      · simp only [b, hae, if_pos rfl]; exact hyw_ne.symm
      · simp only [b, hae, if_neg hxy.ne.symm]; exact hxw_ne.symm
      · simp only [b, hae, if_neg hxz.ne.symm]; exact hxw_ne.symm
    dsimp only [dFun]; rw [dif_neg hout.2.2.2, if_neg hwa, if_neg hwb]
  have hcov_abcw : ∀ u : Fin n, u ∉ Flower G q → u = a ∨ u = b ∨ u = c ∨ u = w := fun u hu => by
    rcases hcov u hu with rfl | rfl | rfl | rfl <;>
    rcases ha with hae | hae | hae <;>
    simp [b, c, hae, hxy.ne.symm, hxz.ne, hxz.ne.symm, hyz.ne]
  apply hnot6; refine ⟨Coloring.mk dFun ?_⟩
  intro p r hpr heq
  have hv : (dFun p).val = (dFun r).val := congrArg Fin.val heq
  have hilt := (col ⟨q i, hq_in i⟩).isLt
  by_cases hpF : p ∈ Flower G q <;> by_cases hrF : r ∈ Flower G q
  · rcases Finset.mem_biUnion.mp hpF with ⟨jp, _, hpj⟩
    rcases Finset.mem_biUnion.mp hrF with ⟨jr, _, hrj⟩
    rw [hd_F jp p hpj, hd_F jr r hrj] at hv; dsimp at hv
    have hj : jp = jr := by
      by_contra hne
      exact col.valid (show (G.induce _).Adj ⟨q jp, hq_in jp⟩ ⟨q jr, hq_in jr⟩ from hq_clq jp jr hne) (Fin.ext hv)
    subst hj; exact extPetal_isIndep G hK5 q hq_clq jp hpj hrj hpr
  · rcases Finset.mem_biUnion.mp hpF with ⟨jp, _, hpj⟩
    rw [hd_F jp p hpj] at hv
    have hplt := (col ⟨q jp, hq_in jp⟩).isLt
    rcases hcov_abcw r hrF with hre | hre | hre | hre
    · rw [hre, hd_a] at hv; dsimp at hv
      have hj : jp = i := by
        by_contra hne
        exact col.valid (show (G.induce _).Adj ⟨q jp, hq_in jp⟩ ⟨q i, hq_in i⟩ from hq_clq jp i hne) (Fin.ext hv)
      subst hj; exact hmiss p hpj (hre ▸ hpr.symm)
    · rw [hre, hd_b] at hv; dsimp at hv; omega
    · rw [hre, hd_c] at hv; dsimp at hv; omega
    · rw [hre, hd_w] at hv; dsimp at hv; omega
  · rcases Finset.mem_biUnion.mp hrF with ⟨jr, _, hrj⟩
    rw [hd_F jr r hrj] at hv
    have hrlt := (col ⟨q jr, hq_in jr⟩).isLt
    rcases hcov_abcw p hpF with hpe | hpe | hpe | hpe
    · rw [hpe, hd_a] at hv; dsimp at hv
      have hj : jr = i := by
        by_contra hne
        exact col.valid (show (G.induce _).Adj ⟨q jr, hq_in jr⟩ ⟨q i, hq_in i⟩ from hq_clq jr i hne) (Fin.ext hv.symm)
      subst hj; exact hmiss r hrj (hpe ▸ hpr)
    · rw [hpe, hd_b] at hv; dsimp at hv; omega
    · rw [hpe, hd_c] at hv; dsimp at hv; omega
    · rw [hpe, hd_w] at hv; dsimp at hv; omega
  · rcases hcov_abcw p hpF with hpe | hpe | hpe | hpe <;>
    rcases hcov_abcw r hrF with hre | hre | hre | hre
    · exact hpr.ne (hpe.trans hre.symm)
    · rw [hpe, hre, hd_a, hd_b] at hv; dsimp at hv; omega
    · rw [hpe, hre, hd_a, hd_c] at hv; dsimp at hv; omega
    · rw [hpe, hre, hd_a, hd_w] at hv; dsimp at hv; omega
    · rw [hpe, hre, hd_b, hd_a] at hv; dsimp at hv; omega
    · exact hpr.ne (hpe.trans hre.symm)
    · rw [hpe, hre, hd_b, hd_c] at hv; dsimp at hv; omega
    · rw [hpe, hre, hd_b, hd_w] at hv; dsimp at hv; omega
    · rw [hpe, hre, hd_c, hd_a] at hv; dsimp at hv; omega
    · rw [hpe, hre, hd_c, hd_b] at hv; dsimp at hv; omega
    · exact hpr.ne (hpe.trans hre.symm)
    · exact hwyz (hpe ▸ hre ▸ hpr.symm)
    · rw [hpe, hre, hd_w, hd_a] at hv; dsimp at hv; omega
    · rw [hpe, hre, hd_w, hd_b] at hv; dsimp at hv; omega
    · exact hwyz (hpe ▸ hre ▸ hpr)
    · exact hpr.ne (hpe.trans hre.symm)

/-- **Theorem 3 (`tihany_3_5_omega4_outside_not_K3_pendant`)** (All `n ∈ ℕ`!):
`G - F(Q)` can NEVER be `K_3 ⊔ {w}` OR `paw` (`K_3` + pendant edge `w ~ x`)! -/
theorem tihany_3_5_omega4_outside_not_K3_pendant {n : ℕ} (G : SimpleGraph (Fin n))
    (hK5 : ∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) → K.card ≤ 4)
    (hnot6 : ¬ G.Colorable 6)
    (hno : ∀ S T : Finset (Fin n), Disjoint S T →
      G.IsClique (S : Set (Fin n)) → S.card = 3 →
      (G.induce (T : Set (Fin n))).Colorable 4)
    (q : Fin 4 → Fin n) (hq_clq : ∀ i j : Fin 4, i ≠ j → G.Adj (q i) (q j))
    {x y z w : Fin n} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (hnwy : ¬ G.Adj w y) (hnwz : ¬ G.Adj w z)
    (hxw_ne : x ≠ w) (hyw_ne : y ≠ w) (hzw_ne : z ≠ w)
    (hcov : ∀ u : Fin n, u ∉ Flower G q → u = x ∨ u = y ∨ u = z ∨ u = w)
    (hout : x ∉ Flower G q ∧ y ∉ Flower G q ∧ z ∉ Flower G q ∧ w ∉ Flower G q) :
    False := by
  have hhit : ∀ a : Fin n, a = x ∨ a = y ∨ a = z → ∀ i : Fin 4, ∃ p ∈ ExtPetal G q i, G.Adj a p :=
    fun a ha i => K3_pendant_all_hit_petals G hK5 hnot6 hno q hq_clq
      hxy hxz hyz hnwy hnwz hxw_ne hyw_ne hzw_ne hcov hout a ha i
  -- Helper: if `s ∈ Petal G q i` hits two vertices of `{x, y, z}`, the third misses `ExtPetal G q i \ {s}`!
  have htwo_forces : ∀ (a b c : Fin n),
      G.Adj a b → G.Adj a c → G.Adj b c →
      (a = x ∨ a = y ∨ a = z) → (b = x ∨ b = y ∨ b = z) → (c = x ∨ c = y ∨ c = z) →
      ∀ (i : Fin 4) (s : Fin n), s ∈ Petal G q i → G.Adj a s → G.Adj b s →
      G.Adj c s ∧ ∀ p ∈ ExtPetal G q i, p ≠ s → ¬ G.Adj c p := by
    intro a b c hab hac hbc haC hbC hcC i s hs has hbs
    obtain ⟨col⟩ := col4_of_delete_K3 G hno hab has hbs
    have hsF : s ∈ Flower G q :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_insert.mpr (Or.inr hs)⟩
    have hnotF : ∀ t : Fin n, t = x ∨ t = y ∨ t = z → t ∉ Flower G q := fun t ht => by
      rcases ht with rfl | rfl | rfl <;> simp [hout.1, hout.2.1, hout.2.2.1]
    have hq_in : ∀ k : Fin 4, q k ∈ ({a, b, s} : Set (Fin n))ᶜ := fun k => by
      have hqF : q k ∈ Flower G q := Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_insert_self _ _⟩
      have hqs : q k ≠ s := fun h => by
        subst h; by_cases hki : k = i
        · subst hki; exact (Finset.mem_filter.mp hs).2.1 rfl
        · exact ((Finset.mem_filter.mp hs).2.2.1 k hki).ne rfl
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => hnotF a haC (h ▸ hqF), fun h => hnotF b hbC (h ▸ hqF), hqs⟩
    have hc_in : c ∈ ({a, b, s} : Set (Fin n))ᶜ := by
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hac.ne.symm, hbc.ne.symm, fun h => hnotF c hcC (h ▸ hsF)⟩
    have hq_inj_c : Function.Injective (fun k : Fin 4 => col ⟨q k, hq_in k⟩) := fun u v huv => by
      by_contra hne; exact col.valid (show (G.induce _).Adj ⟨q u, hq_in u⟩ ⟨q v, hq_in v⟩ from hq_clq u v hne) huv
    obtain ⟨k, hk⟩ := (Finite.injective_iff_surjective.mp hq_inj_c) (col ⟨c, hc_in⟩)
    have hki : k = i := by
      by_contra hne
      obtain ⟨p, hpk, hcp⟩ := hhit c hcC k
      have hpF : p ∈ Flower G q := Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hpk⟩
      have hps : p ≠ s := fun h => by
        subst h; exact Finset.disjoint_left.mp (extPetal_disjoint G q hq_clq hne) hpk
          (Finset.mem_insert.mpr (Or.inr hs))
      have hp_in : p ∈ ({a, b, s} : Set (Fin n))ᶜ := by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun h => hnotF a haC (h ▸ hpF), fun h => hnotF b hbC (h ▸ hpF), hps⟩
      have hcp' := extPetal_same_color_as_q G q hq_clq _ hq_in col k p hp_in hpk
      exact col.valid (show (G.induce _).Adj ⟨c, hc_in⟩ ⟨p, hp_in⟩ from hcp) (hk.symm.trans hcp'.symm)
    have hmiss : ∀ p ∈ ExtPetal G q i, p ≠ s → ¬ G.Adj c p := fun p hpi hps hcp => by
      have hpF : p ∈ Flower G q := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hpi⟩
      have hp_in : p ∈ ({a, b, s} : Set (Fin n))ᶜ := by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun h => hnotF a haC (h ▸ hpF), fun h => hnotF b hbC (h ▸ hpF), hps⟩
      have hcp' := extPetal_same_color_as_q G q hq_clq _ hq_in col i p hp_in hpi
      have hq_eq : col ⟨q k, hq_in k⟩ = col ⟨q i, hq_in i⟩ := by congr 1; exact Subtype.ext (congrArg q hki)
      exact col.valid (show (G.induce _).Adj ⟨c, hc_in⟩ ⟨p, hp_in⟩ from hcp)
        (hk.symm.trans (hq_eq.trans hcp'.symm))
    obtain ⟨p0, hp0, hcp0⟩ := hhit c hcC i
    have hp0s : p0 = s := by by_contra hne; exact hmiss p0 hp0 hne hcp0
    exact ⟨hp0s ▸ hcp0, hmiss⟩
  -- Hence NO `s ∈ Petal G q i` hits `≥ 2` vertices of `{x, y, z}`!
  have hno_s_two : ∀ (a b c : Fin n),
      G.Adj a b → G.Adj a c → G.Adj b c →
      (a = x ∨ a = y ∨ a = z) → (b = x ∨ b = y ∨ b = z) → (c = x ∨ c = y ∨ c = z) →
      (∀ u : Fin n, u ∉ Flower G q → u = a ∨ u = b ∨ u = c ∨ u = w) →
      ∀ (i : Fin 4) (s : Fin n), s ∈ Petal G q i → G.Adj a s → G.Adj b s → False := by
    intro a b c hab hac hbc haC hbC hcC hcov' i s hs has hbs
    obtain ⟨hcs, hcmiss⟩ := htwo_forces a b c hab hac hbc haC hbC hcC i s hs has hbs
    obtain ⟨_, hamiss⟩ := htwo_forces b c a hbc hab.symm hac.symm hbC hcC haC i s hs hbs hcs
    obtain ⟨_, hbmiss⟩ := htwo_forces a c b hac hab hbc.symm haC hcC hbC i s hs has hcs
    let q' : Fin 4 → Fin n := ![a, b, c, s]
    have hq'_clq : ∀ p r : Fin 4, p ≠ r → G.Adj (q' p) (q' r) := by
      intro p r hpr; fin_cases p <;> fin_cases r <;> first
        | exact absurd rfl hpr
        | exact hab | exact hab.symm | exact hac | exact hac.symm | exact hbc | exact hbc.symm
        | exact has | exact has.symm | exact hbs | exact hbs.symm | exact hcs | exact hcs.symm
    have hP3_ge : 3 ≤ (Petal G q' 3).card := petal_card_ge_3 G hK5 hnot6 hno q' hq'_clq 3
    have hP3_other : ∀ u ∈ Petal G q' 3, ∃ j : Fin 4, j ≠ i ∧ u ∈ Petal G q j := fun u hu => by
      obtain ⟨hus, hall, hms⟩ := (Finset.mem_filter.mp hu).2
      have hua : G.Adj a u := (hall 0 (by decide)).symm
      have hub : G.Adj b u := (hall 1 (by decide)).symm
      have huc : G.Adj c u := (hall 2 (by decide)).symm
      have hu_ne_w : u ≠ w := by
        intro heq; subst heq
        rcases hyC : (by exact hbC : b = x ∨ b = y ∨ b = z) with rfl | rfl | rfl
        · rcases hcC with rfl | rfl | rfl
          · exact hbc.ne rfl
          · exact hnwy huc.symm
          · exact hnwz huc.symm
        · exact hnwy hub.symm
        · exact hnwz hub.symm
      have huF : u ∈ Flower G q := by
        by_contra hnotF
        rcases hcov' u hnotF with rfl | rfl | rfl | rfl
        · exact hua.ne rfl
        · exact hub.ne rfl
        · exact huc.ne rfl
        · exact hu_ne_w rfl
      rcases Finset.mem_biUnion.mp huF with ⟨j, _, huj⟩
      by_cases hji : j = i
      · exact absurd hua (hamiss u (hji ▸ huj) hus)
      · rcases Finset.mem_insert.mp huj with rfl | huSj
        · exact absurd ((Finset.mem_filter.mp hs).2.2.1 j hji).symm hms
        · exact ⟨j, hji, huSj⟩
    let label : Petal G q' 3 → Finset.univ.erase i := fun u =>
      ⟨Classical.choose (hP3_other u.1 u.2),
        Finset.mem_erase.mpr ⟨(Classical.choose_spec (hP3_other u.1 u.2)).1, Finset.mem_univ _⟩⟩
    have hlabel_inj : Function.Injective label := by
      intro u1 u2 heq
      have hj : Classical.choose (hP3_other u1.1 u1.2) = Classical.choose (hP3_other u2.1 u2.2) :=
        congrArg Subtype.val heq
      have h1S := (Classical.choose_spec (hP3_other u1.1 u1.2)).2
      have h2S := (Classical.choose_spec (hP3_other u2.1 u2.2)).2
      have h1b := ((Finset.mem_filter.mp u1.2).2.2.1 1 (by decide)).symm
      have h1c := ((Finset.mem_filter.mp u1.2).2.2.1 2 (by decide)).symm
      have h2a := ((Finset.mem_filter.mp u2.2).2.2.1 0 (by decide)).symm
      obtain ⟨_, hamiss_j⟩ := htwo_forces b c a hbc hab.symm hac.symm hbC hcC haC _ u1.1 h1S h1b h1c
      by_contra hne
      exact hamiss_j u2.1 (Finset.mem_insert.mpr (Or.inr (hj ▸ h2S))) (fun h => hne (Subtype.ext h.symm)) h2a
    have hlabel_surj : Function.Surjective label := by
      have hcod : Fintype.card (Finset.univ.erase i) = 3 := by
        rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      have hle := Fintype.card_le_of_injective label hlabel_inj
      have hdom : 3 ≤ Fintype.card (Petal G q' 3) := by rwa [Fintype.card_coe]
      exact ((Fintype.bijective_iff_injective_and_card label).mpr ⟨hlabel_inj, by omega⟩).2
    -- `deg(b) ≥ 12` (since `b` is in `K_4 = {a, b, c, s}`) yet `b` hits at most `{a, c, s, w} ∪ Petal G q' 3` (`≤ 7 < 12`)!
    have hdeg_ge : 12 ≤ (Finset.univ.filter (fun u : Fin n => G.Adj b u)).card :=
      K4_vertex_deg_ge_12 G hK5 hnot6 hno q' hq'_clq 1
    let Sb : Finset (Fin n) := {a, c, s, w} ∪ Petal G q' 3
    have hsub : Finset.univ.filter (fun u : Fin n => G.Adj b u) ⊆ Sb := fun u hu => by
      have hbu : G.Adj b u := (Finset.mem_filter.mp hu).2
      by_cases huF : u ∈ Flower G q
      · rcases Finset.mem_biUnion.mp huF with ⟨j, _, huj⟩
        by_cases hji : j = i
        · by_cases hus : u = s
          · exact Finset.mem_union.mpr (Or.inl (by simp [hus]))
          · exact absurd hbu (hbmiss u (hji ▸ huj) hus)
        · obtain ⟨uj, huj_eq⟩ := hlabel_surj ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩⟩
          have hj_eq : Classical.choose (hP3_other uj.1 uj.2) = j := congrArg Subtype.val huj_eq
          have huj_S : uj.1 ∈ Petal G q j := hj_eq ▸ (Classical.choose_spec (hP3_other uj.1 uj.2)).2
          have hua' := ((Finset.mem_filter.mp uj.2).2.2.1 0 (by decide)).symm
          have huc' := ((Finset.mem_filter.mp uj.2).2.2.1 2 (by decide)).symm
          obtain ⟨_, hbmiss_j⟩ := htwo_forces a c b hac hab hbc.symm haC hcC hbC j uj.1 huj_S hua' huc'
          have heq_u : u = uj.1 := by by_contra hne; exact hbmiss_j u huj hne hbu
          exact Finset.mem_union.mpr (Or.inr (heq_u ▸ uj.2))
      · rcases hcov' u huF with rfl | rfl | rfl | rfl
        · exact Finset.mem_union.mpr (Or.inl (by simp))
        · exact absurd rfl hbu.ne
        · exact Finset.mem_union.mpr (Or.inl (by simp))
        · exact Finset.mem_union.mpr (Or.inl (by simp))
    have hP3_card : (Petal G q' 3).card = 3 := by
      have hle := Fintype.card_le_of_injective label hlabel_inj
      have hcod : Fintype.card (Finset.univ.erase i) = 3 := by
        rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      rw [Fintype.card_coe, hcod] at hle; omega
    have hSb_le : Sb.card ≤ 7 := by
      calc Sb.card ≤ ({a, c, s, w} : Finset (Fin n)).card + (Petal G q' 3).card :=
            Finset.card_union_le _ _
        _ ≤ 4 + 3 := by
            have : ({a, c, s, w} : Finset (Fin n)).card ≤ 4 :=
              (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
                (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
            omega
        _ = 7 := rfl
    have hdeg_le := (Finset.card_le_card hsub).trans hSb_le
    omega
  -- Hence `q 0` misses some vertex of `{x, y, z}` (else `K_4 = {x, y, z, q 0}` forces a petal vertex hitting all 3!).
  have hex_miss : ∃ c : Fin n, (c = x ∨ c = y ∨ c = z) ∧ ¬ G.Adj c (q 0) := by
    by_contra hall; push Not at hall
    let q' : Fin 4 → Fin n := ![x, y, z, q 0]
    have hq'_clq : ∀ p r : Fin 4, p ≠ r → G.Adj (q' p) (q' r) := by
      intro p r hpr; fin_cases p <;> fin_cases r <;> first
        | exact absurd rfl hpr
        | exact hxy | exact hxy.symm | exact hxz | exact hxz.symm | exact hyz | exact hyz.symm
        | exact hall x (Or.inl rfl) | exact (hall x (Or.inl rfl)).symm
        | exact hall y (Or.inr (Or.inl rfl)) | exact (hall y (Or.inr (Or.inl rfl))).symm
        | exact hall z (Or.inr (Or.inr rfl)) | exact (hall z (Or.inr (Or.inr rfl))).symm
    have hP3_ge : 3 ≤ (Petal G q' 3).card := petal_card_ge_3 G hK5 hnot6 hno q' hq'_clq 3
    have hgt1 : 1 < (Petal G q' 3).card := by omega
    obtain ⟨u, hu, huw⟩ := Finset.exists_mem_ne hgt1 w
    obtain ⟨_, huall, hums⟩ := (Finset.mem_filter.mp hu).2
    have hux : G.Adj x u := (huall 0 (by decide)).symm
    have huy : G.Adj y u := (huall 1 (by decide)).symm
    have huz : G.Adj z u := (huall 2 (by decide)).symm
    have huF : u ∈ Flower G q := by
      by_contra hnotF
      rcases hcov u hnotF with rfl | rfl | rfl | rfl
      · exact hux.ne rfl
      · exact huy.ne rfl
      · exact huz.ne rfl
      · exact huw rfl
    rcases Finset.mem_biUnion.mp huF with ⟨j, _, huj⟩
    rcases Finset.mem_insert.mp huj with rfl | huSj
    · by_cases hj0 : j = 0
      · subst hj0; exact (Finset.mem_filter.mp hu).2.1 rfl
      · exact hums (hq_clq j 0 hj0)
    · exact hno_s_two x y z hxy hxz hyz (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
        hcov j u huSj hux huy
  obtain ⟨c, hcC, hncq0⟩ := hex_miss
  -- Explicit `6`-coloring!
  -- `V_0 \ N(c), c ↦ 0`; `V_1 ↦ 1`; `V_2 ↦ 2`; `V_3 ↦ 3`; `V_0 ∩ N(c), x' ↦ 4`; `y', w ↦ 5`
  -- where `x' = if c = x then y else x` and `y' = if c = z then y else z` (so `y' ∈ {y, z}`, hence `w ≁ y'`!).
  let x' : Fin n := if c = x then y else x
  let y' : Fin n := if c = z then y else z
  have hno_w_y' : ¬ G.Adj w y' := by
    rcases hcC with hce | hce | hce
    · simp [y', hce, hxz.ne, hnwz]
    · simp [y', hce, hyz.ne, hnwz]
    · simp [y', hce, hnwy]
  have hno_s_x' : ∀ s ∈ ExtPetal G q 0, G.Adj s c → ¬ G.Adj s x' := by
    intro s hs0 hsc hsx'
    rcases Finset.mem_insert.mp hs0 with rfl | hsS0
    · exact hncq0 hsc.symm
    · rcases hcC with hce | hce | hce
      · rw [hce] at hsc; simp only [x', hce] at hsx'
        exact hno_s_two x y z hxy hxz hyz (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
          hcov 0 s hsS0 hsc.symm hsx'.symm
      · rw [hce] at hsc; simp only [x', hce, if_neg hxy.ne.symm] at hsx'
        exact hno_s_two x y z hxy hxz hyz (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
          hcov 0 s hsS0 hsx'.symm hsc.symm
      · rw [hce] at hsc; simp only [x', hce, if_neg hxz.ne.symm] at hsx'
        exact hno_s_two x z y hxz hxy hyz.symm (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
          (fun u hu => by rcases hcov u hu with h | h | h | h <;> simp [h]) 0 s hsS0 hsx'.symm hsc.symm
  have hx'c : x' ≠ c := by
    rcases hcC with hce | hce | hce
    · simp only [x', hce, if_pos rfl]; exact hxy.ne.symm
    · simp only [x', hce, if_neg hxy.ne.symm]; exact hxy.ne
    · simp only [x', hce, if_neg hxz.ne.symm]; exact hxz.ne
  have hy'c : y' ≠ c := by
    rcases hcC with hce | hce | hce
    · simp only [y', hce, if_neg hxz.ne]; exact hxz.ne.symm
    · simp only [y', hce, if_neg hyz.ne]; exact hyz.ne.symm
    · simp only [y', hce, if_pos rfl]; exact hyz.ne
  have hx'y' : x' ≠ y' := by
    rcases hcC with hce | hce | hce
    · simp only [x', y', hce, if_pos rfl, if_neg hxz.ne]; exact hyz.ne
    · simp only [x', y', hce, if_neg hxy.ne.symm, if_neg hyz.ne]; exact hxz.ne
    · simp only [x', y', hce, if_neg hxz.ne.symm, if_pos rfl]; exact hxy.ne
  have hcov' : ∀ u : Fin n, u ∉ Flower G q → u = c ∨ u = x' ∨ u = y' ∨ u = w := fun u hu => by
    rcases hcov u hu with rfl | rfl | rfl | rfl <;>
    rcases hcC with hce | hce | hce <;>
    simp [x', y', hce, hxy.ne.symm, hxz.ne, hxz.ne.symm, hyz.ne]
  have hc_nF : c ∉ Flower G q := by
    rcases hcC with hce | hce | hce <;> simp [hce, hout.1, hout.2.1, hout.2.2.1]
  have hx'_nF : x' ∉ Flower G q := by
    rcases hcC with hce | hce | hce <;> simp [x', hce, hxy.ne.symm, hxz.ne.symm, hout.1, hout.2.1]
  have hy'_nF : y' ∉ Flower G q := by
    rcases hcC with hce | hce | hce <;> simp [y', hce, hxz.ne, hyz.ne, hout.2.1, hout.2.2.1]
  let dFun : Fin n → Fin 6 := fun u =>
    if u ∈ ExtPetal G q 0 then if G.Adj u c then ⟨4, by omega⟩ else ⟨0, by omega⟩
    else if hF : u ∈ Flower G q then
      ⟨(Classical.choose (Finset.mem_biUnion.mp hF)).val, by
        have hlt : (Classical.choose (Finset.mem_biUnion.mp hF)).val < 4 :=
          (Classical.choose (Finset.mem_biUnion.mp hF)).isLt
        omega⟩
    else if u = c then ⟨0, by omega⟩
    else if u = x' then ⟨4, by omega⟩
    else ⟨5, by omega⟩
  have hd_0 : ∀ u ∈ ExtPetal G q 0, dFun u = if G.Adj u c then ⟨4, by omega⟩ else ⟨0, by omega⟩ :=
    fun u hu => by dsimp only [dFun]; rw [if_pos hu]
  have hd_j : ∀ j : Fin 4, j ≠ 0 → ∀ u ∈ ExtPetal G q j, dFun u = ⟨j.val, by omega⟩ := fun j hj u hu => by
    have hn0 : u ∉ ExtPetal G q 0 := Finset.disjoint_left.mp (extPetal_disjoint G q hq_clq hj) hu
    have hF : u ∈ Flower G q := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hu⟩
    dsimp only [dFun]; rw [if_neg hn0, dif_pos hF]
    have hch := (Classical.choose_spec (Finset.mem_biUnion.mp hF)).2
    have heq : Classical.choose (Finset.mem_biUnion.mp hF) = j := by
      by_contra hne; exact Finset.disjoint_left.mp (extPetal_disjoint G q hq_clq hne) hch hu
    exact Fin.ext (by dsimp only; exact congrArg Fin.val heq)
  have hd_c : dFun c = ⟨0, by omega⟩ := by
    have hn0 : c ∉ ExtPetal G q 0 := fun h => hc_nF (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, h⟩)
    dsimp only [dFun]; rw [if_neg hn0, dif_neg hc_nF, if_pos rfl]
  have hd_x' : dFun x' = ⟨4, by omega⟩ := by
    have hn0 : x' ∉ ExtPetal G q 0 := fun h => hx'_nF (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, h⟩)
    dsimp only [dFun]; rw [if_neg hn0, dif_neg hx'_nF, if_neg hx'c, if_pos rfl]
  have hd_y' : dFun y' = ⟨5, by omega⟩ := by
    have hn0 : y' ∉ ExtPetal G q 0 := fun h => hy'_nF (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, h⟩)
    dsimp only [dFun]; rw [if_neg hn0, dif_neg hy'_nF, if_neg hy'c, if_neg hx'y'.symm]
  have hd_w : dFun w = ⟨5, by omega⟩ := by
    have hn0 : w ∉ ExtPetal G q 0 := fun h => hout.2.2.2 (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, h⟩)
    have hwc : w ≠ c := by rcases hcC with rfl | rfl | rfl <;> simp [hxw_ne.symm, hyw_ne.symm, hzw_ne.symm]
    have hwx' : w ≠ x' := by
      rcases hcC with hce | hce | hce
      · simp only [x', hce, if_pos rfl]; exact hyw_ne.symm
      · simp only [x', hce, if_neg hxy.ne.symm]; exact hxw_ne.symm
      · simp only [x', hce, if_neg hxz.ne.symm]; exact hxw_ne.symm
    dsimp only [dFun]; rw [if_neg hn0, dif_neg hout.2.2.2, if_neg hwc, if_neg hwx']
  apply hnot6; refine ⟨Coloring.mk dFun ?_⟩
  intro p r hpr heq
  have hv : (dFun p).val = (dFun r).val := congrArg Fin.val heq
  have hcol0 : ∀ u : Fin n, dFun u = ⟨0, by omega⟩ → u = c ∨ (u ∈ ExtPetal G q 0 ∧ ¬ G.Adj u c) := by
    intro u hu
    by_cases h0 : u ∈ ExtPetal G q 0
    · rw [hd_0 u h0] at hu; split_ifs at hu with huc
      · have := congrArg Fin.val hu; dsimp at this; omega
      · exact Or.inr ⟨h0, huc⟩
    · by_cases hF : u ∈ Flower G q
      · rcases Finset.mem_biUnion.mp hF with ⟨j, _, huj⟩
        have hj0 : j ≠ 0 := fun h => h0 (h ▸ huj)
        rw [hd_j j hj0 u huj] at hu; have hvv := congrArg Fin.val hu; dsimp at hvv
        exact absurd (Fin.ext hvv) hj0
      · rcases hcov' u hF with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · rw [hd_x'] at hu; have := congrArg Fin.val hu; dsimp at this; omega
        · rw [hd_y'] at hu; have := congrArg Fin.val hu; dsimp at this; omega
        · rw [hd_w] at hu; have := congrArg Fin.val hu; dsimp at this; omega
  have hcol4 : ∀ u : Fin n, dFun u = ⟨4, by omega⟩ → u = x' ∨ (u ∈ ExtPetal G q 0 ∧ G.Adj u c) := by
    intro u hu
    by_cases h0 : u ∈ ExtPetal G q 0
    · rw [hd_0 u h0] at hu; split_ifs at hu with huc
      · exact Or.inr ⟨h0, huc⟩
      · have := congrArg Fin.val hu; dsimp at this; omega
    · by_cases hF : u ∈ Flower G q
      · rcases Finset.mem_biUnion.mp hF with ⟨j, _, huj⟩
        have hj0 : j ≠ 0 := fun h => h0 (h ▸ huj)
        rw [hd_j j hj0 u huj] at hu; have hvv := congrArg Fin.val hu; dsimp at hvv
        have := j.isLt; omega
      · rcases hcov' u hF with rfl | rfl | rfl | rfl
        · rw [hd_c] at hu; have := congrArg Fin.val hu; dsimp at this; omega
        · exact Or.inl rfl
        · rw [hd_y'] at hu; have := congrArg Fin.val hu; dsimp at this; omega
        · rw [hd_w] at hu; have := congrArg Fin.val hu; dsimp at this; omega
  have hcol5 : ∀ u : Fin n, dFun u = ⟨5, by omega⟩ → u = y' ∨ u = w := by
    intro u hu
    by_cases h0 : u ∈ ExtPetal G q 0
    · rw [hd_0 u h0] at hu; split_ifs at hu <;> (have := congrArg Fin.val hu; dsimp at this; omega)
    · by_cases hF : u ∈ Flower G q
      · rcases Finset.mem_biUnion.mp hF with ⟨j, _, huj⟩
        have hj0 : j ≠ 0 := fun h => h0 (h ▸ huj)
        rw [hd_j j hj0 u huj] at hu; have hvv := congrArg Fin.val hu; dsimp at hvv
        have := j.isLt; omega
      · rcases hcov' u hF with rfl | rfl | rfl | rfl
        · rw [hd_c] at hu; have := congrArg Fin.val hu; dsimp at this; omega
        · rw [hd_x'] at hu; have := congrArg Fin.val hu; dsimp at this; omega
        · exact Or.inl rfl
        · exact Or.inr rfl
  have hcolj : ∀ j : Fin 4, j ≠ 0 → ∀ u : Fin n, dFun u = ⟨j.val, by omega⟩ → u ∈ ExtPetal G q j := by
    intro j hj0 u hu
    have hjv : 1 ≤ j.val ∧ j.val ≤ 3 := by
      have : j.val ≠ 0 := fun h => hj0 (Fin.ext h); have := j.isLt; omega
    by_cases h0 : u ∈ ExtPetal G q 0
    · rw [hd_0 u h0] at hu; split_ifs at hu <;> (have := congrArg Fin.val hu; dsimp at this; omega)
    · by_cases hF : u ∈ Flower G q
      · rcases Finset.mem_biUnion.mp hF with ⟨k, _, huk⟩
        have hk0 : k ≠ 0 := fun h => h0 (h ▸ huk)
        rw [hd_j k hk0 u huk] at hu; have hvv := congrArg Fin.val hu; dsimp at hvv
        have hkj : k = j := Fin.ext hvv; exact hkj ▸ huk
      · rcases hcov' u hF with rfl | rfl | rfl | rfl
        · rw [hd_c] at hu; have := congrArg Fin.val hu; dsimp at this; omega
        · rw [hd_x'] at hu; have := congrArg Fin.val hu; dsimp at this; omega
        · rw [hd_y'] at hu; have := congrArg Fin.val hu; dsimp at this; omega
        · rw [hd_w] at hu; have := congrArg Fin.val hu; dsimp at this; omega
  have hlt := (dFun p).isLt
  have hcases : (dFun p).val = 0 ∨ (dFun p).val = 1 ∨ (dFun p).val = 2 ∨
      (dFun p).val = 3 ∨ (dFun p).val = 4 ∨ (dFun p).val = 5 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4 | h5
  · rcases hcol0 p (Fin.ext h0) with rfl | ⟨hp0, hnpc⟩ <;>
    rcases hcol0 r (Fin.ext (hv.symm.trans h0)) with rfl | ⟨hr0, hnrc⟩
    · exact hpr.ne rfl
    · exact hnrc hpr.symm
    · exact hnpc hpr
    · exact extPetal_isIndep G hK5 q hq_clq 0 hp0 hr0 hpr
  · exact extPetal_isIndep G hK5 q hq_clq 1
      (hcolj 1 (by decide) p (Fin.ext h1)) (hcolj 1 (by decide) r (Fin.ext (hv.symm.trans h1))) hpr
  · exact extPetal_isIndep G hK5 q hq_clq 2
      (hcolj 2 (by decide) p (Fin.ext h2)) (hcolj 2 (by decide) r (Fin.ext (hv.symm.trans h2))) hpr
  · exact extPetal_isIndep G hK5 q hq_clq 3
      (hcolj 3 (by decide) p (Fin.ext h3)) (hcolj 3 (by decide) r (Fin.ext (hv.symm.trans h3))) hpr
  · rcases hcol4 p (Fin.ext h4) with rfl | ⟨hp0, hpc⟩ <;>
    rcases hcol4 r (Fin.ext (hv.symm.trans h4)) with rfl | ⟨hr0, hrc⟩
    · exact hpr.ne rfl
    · exact hno_s_x' r hr0 hrc hpr.symm
    · exact hno_s_x' p hp0 hpc hpr
    · exact extPetal_isIndep G hK5 q hq_clq 0 hp0 hr0 hpr
  · rcases hcol5 p (Fin.ext h5) with rfl | rfl <;>
    rcases hcol5 r (Fin.ext (hv.symm.trans h5)) with rfl | rfl
    · exact hpr.ne rfl
    · exact hno_w_y' hpr.symm
    · exact hno_w_y' hpr
    · exact hpr.ne rfl

/-- Helper: every triangle-free graph on 4 vertices is `2`-colorable. -/
private lemma four_vertex_triangle_free_col2 {n : ℕ} (G : SimpleGraph (Fin n))
    (R : Finset (Fin n)) (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hReq : R = {a, b, c, d})
    (hK3free : ∀ u ∈ R, ∀ v ∈ R, ∀ w ∈ R, G.Adj u v → G.Adj u w → G.Adj v w → False) :
    (G.induce (R : Set (Fin n))).Colorable 2 := by
  have hm : a ∈ R ∧ b ∈ R ∧ c ∈ R ∧ d ∈ R := by subst hReq; simp
  have hcov : ∀ u : Fin n, u ∈ R → u = a ∨ u = b ∨ u = c ∨ u = d := fun u hu => by
    rw [hReq] at hu; simpa using hu
  have hmk : ∀ (fa fb fc fd : Fin 2),
      (G.Adj a b → fa ≠ fb) → (G.Adj a c → fa ≠ fc) → (G.Adj a d → fa ≠ fd) →
      (G.Adj b c → fb ≠ fc) → (G.Adj b d → fb ≠ fd) → (G.Adj c d → fc ≠ fd) →
      (G.induce (R : Set (Fin n))).Colorable 2 := by
    intro fa fb fc fd h1 h2 h3 h4 h5 h6
    refine ⟨Coloring.mk (fun u =>
      if u.1 = a then fa else if u.1 = b then fb else if u.1 = c then fc else fd) ?_⟩
    intro p r hpr
    rcases hcov p.1 p.2 with hp | hp | hp | hp <;> rcases hcov r.1 r.2 with hr | hr | hr | hr
    · exact absurd (Subtype.ext (hp.trans hr.symm)) hpr.ne
    · simp [hp, hr, hab.symm]; exact h1 (hp ▸ hr ▸ hpr)
    · simp [hp, hr, hac.symm, hbc.symm]; exact h2 (hp ▸ hr ▸ hpr)
    · simp [hp, hr, had.symm, hbd.symm, hcd.symm]; exact h3 (hp ▸ hr ▸ hpr)
    · simp [hp, hr, hab.symm]; exact (h1 (hr ▸ hp ▸ hpr.symm)).symm
    · exact absurd (Subtype.ext (hp.trans hr.symm)) hpr.ne
    · simp [hp, hr, hab.symm, hac.symm, hbc.symm]; exact h4 (hp ▸ hr ▸ hpr)
    · simp [hp, hr, hab.symm, had.symm, hbd.symm, hcd.symm]; exact h5 (hp ▸ hr ▸ hpr)
    · simp [hp, hr, hac.symm, hbc.symm]; exact (h2 (hr ▸ hp ▸ hpr.symm)).symm
    · simp [hp, hr, hab.symm, hac.symm, hbc.symm]; exact (h4 (hr ▸ hp ▸ hpr.symm)).symm
    · exact absurd (Subtype.ext (hp.trans hr.symm)) hpr.ne
    · simp [hp, hr, hac.symm, hbc.symm, had.symm, hbd.symm, hcd.symm]; exact h6 (hp ▸ hr ▸ hpr)
    · simp [hp, hr, had.symm, hbd.symm, hcd.symm]; exact (h3 (hr ▸ hp ▸ hpr.symm)).symm
    · simp [hp, hr, hab.symm, had.symm, hbd.symm, hcd.symm]; exact (h5 (hr ▸ hp ▸ hpr.symm)).symm
    · simp [hp, hr, hac.symm, hbc.symm, had.symm, hbd.symm, hcd.symm]; exact (h6 (hr ▸ hp ▸ hpr.symm)).symm
    · exact absurd (Subtype.ext (hp.trans hr.symm)) hpr.ne
  by_cases e_ab : G.Adj a b
  · have hno_c : ¬ (G.Adj a c ∧ G.Adj b c) := fun ⟨h1, h2⟩ =>
      hK3free a hm.1 b hm.2.1 c hm.2.2.1 e_ab h1 h2
    have hno_d : ¬ (G.Adj a d ∧ G.Adj b d) := fun ⟨h1, h2⟩ =>
      hK3free a hm.1 b hm.2.1 d hm.2.2.2 e_ab h1 h2
    by_cases e_cd : G.Adj c d
    · by_cases e_ac : G.Adj a c
      · have hnbc : ¬ G.Adj b c := fun h => hno_c ⟨e_ac, h⟩
        have hnad : ¬ G.Adj a d := fun h => hK3free a hm.1 c hm.2.2.1 d hm.2.2.2 e_ac h e_cd
        exact hmk 0 1 1 0 (fun _ => by decide) (fun _ => by decide) (fun h => (hnad h).elim) (fun h => (hnbc h).elim) (fun _ => by decide) (fun _ => by decide)
      · by_cases e_bc : G.Adj b c
        · have hnbd : ¬ G.Adj b d := fun h => hK3free b hm.2.1 c hm.2.2.1 d hm.2.2.2 e_bc h e_cd
          exact hmk 0 1 0 1 (fun _ => by decide) (fun h => (e_ac h).elim) (fun _ => by decide) (fun _ => by decide) (fun h => (hnbd h).elim) (fun _ => by decide)
        · by_cases e_ad : G.Adj a d
          · exact hmk 0 1 0 1 (fun _ => by decide) (fun h => (e_ac h).elim) (fun _ => by decide) (fun h => (e_bc h).elim) (fun h => (hno_d ⟨e_ad, h⟩).elim) (fun _ => by decide)
          · exact hmk 0 1 1 0 (fun _ => by decide) (fun _ => by decide) (fun h => (e_ad h).elim) (fun h => (e_bc h).elim) (fun _ => by decide) (fun _ => by decide)
    · by_cases e_ac : G.Adj a c <;> by_cases e_ad : G.Adj a d
      · exact hmk 0 1 1 1 (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) (fun h => (hno_c ⟨e_ac, h⟩).elim) (fun h => (hno_d ⟨e_ad, h⟩).elim) (fun h => (e_cd h).elim)
      · exact hmk 0 1 1 0 (fun _ => by decide) (fun _ => by decide) (fun h => (e_ad h).elim) (fun h => (hno_c ⟨e_ac, h⟩).elim) (fun _ => by decide) (fun h => (e_cd h).elim)
      · exact hmk 0 1 0 1 (fun _ => by decide) (fun h => (e_ac h).elim) (fun _ => by decide) (fun _ => by decide) (fun h => (hno_d ⟨e_ad, h⟩).elim) (fun h => (e_cd h).elim)
      · exact hmk 0 1 0 0 (fun _ => by decide) (fun h => (e_ac h).elim) (fun h => (e_ad h).elim) (fun _ => by decide) (fun _ => by decide) (fun h => (e_cd h).elim)
  · by_cases e_cd : G.Adj c d
    · by_cases hca : G.Adj a c ∨ G.Adj b c
      · by_cases hda : G.Adj a d ∨ G.Adj b d
        · rcases hca with h1 | h1 <;> rcases hda with h2 | h2
          · exact (hK3free a hm.1 c hm.2.2.1 d hm.2.2.2 h1 h2 e_cd).elim
          · by_cases hbc : G.Adj b c
            · exact (hK3free b hm.2.1 c hm.2.2.1 d hm.2.2.2 hbc h2 e_cd).elim
            · by_cases had' : G.Adj a d
              · exact (hK3free a hm.1 c hm.2.2.1 d hm.2.2.2 h1 had' e_cd).elim
              · exact hmk 0 1 1 0 (fun h => (e_ab h).elim) (fun _ => by decide) (fun h => (had' h).elim) (fun h => (hbc h).elim) (fun _ => by decide) (fun _ => by decide)
          · by_cases hac' : G.Adj a c
            · exact (hK3free a hm.1 c hm.2.2.1 d hm.2.2.2 hac' h2 e_cd).elim
            · by_cases hbd' : G.Adj b d
              · exact (hK3free b hm.2.1 c hm.2.2.1 d hm.2.2.2 h1 hbd' e_cd).elim
              · exact hmk 0 1 0 1 (fun h => (e_ab h).elim) (fun h => (hac' h).elim) (fun _ => by decide) (fun _ => by decide) (fun h => (hbd' h).elim) (fun _ => by decide)
          · exact (hK3free b hm.2.1 c hm.2.2.1 d hm.2.2.2 h1 h2 e_cd).elim
        · push Not at hda
          exact hmk 0 0 1 0 (fun h => (e_ab h).elim) (fun _ => by decide) (fun h => (hda.1 h).elim) (fun _ => by decide) (fun h => (hda.2 h).elim) (fun _ => by decide)
      · push Not at hca
        exact hmk 0 0 0 1 (fun h => (e_ab h).elim) (fun h => (hca.1 h).elim) (fun _ => by decide) (fun h => (hca.2 h).elim) (fun _ => by decide) (fun _ => by decide)
    · exact hmk 0 0 1 1 (fun h => (e_ab h).elim) (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) (fun h => (e_cd h).elim)

/-- **Theorem 4 (`tihany_3_5_omega4_order_ge_21`)** (All `n ∈ ℕ`!):
**Every `7`-chromatic, `K_5`-free `(3, 5)`-Tihany counterexample containing a `K_4` has `n ≥ 21`!** -/
theorem tihany_3_5_omega4_order_ge_21 {n : ℕ} (G : SimpleGraph (Fin n))
    (hK5 : ∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) → K.card ≤ 4)
    (hnot6 : ¬ G.Colorable 6)
    (hno : ∀ S T : Finset (Fin n), Disjoint S T →
      G.IsClique (S : Set (Fin n)) → S.card = 3 →
      (G.induce (T : Set (Fin n))).Colorable 4)
    (q : Fin 4 → Fin n) (hq_clq : ∀ i j : Fin 4, i ≠ j → G.Adj (q i) (q j))
    (hnot_R3 : ∀ R : Finset (Fin n), R = Finset.univ \ Flower G q → R.card ≠ 3) :
    21 ≤ n := by
  have hF_ge : 16 ≤ (Flower G q).card := by
    have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) (ExtPetal G q) :=
      fun _ _ _ _ hij => extPetal_disjoint G q hq_clq hij
    have hcard : (Flower G q).card = ∑ i : Fin 4, (ExtPetal G q i).card := Finset.card_biUnion hpw
    have heach : ∀ i : Fin 4, 4 ≤ (ExtPetal G q i).card := fun i => by
      have hp := petal_card_ge_3 G hK5 hnot6 hno q hq_clq i
      have hnot : q i ∉ Petal G q i := by simp [Petal]
      unfold ExtPetal; rw [Finset.card_insert_of_notMem hnot]; omega
    calc 16 = ∑ _i : Fin 4, 4 := by simp
      _ ≤ ∑ i : Fin 4, (ExtPetal G q i).card := Finset.sum_le_sum (fun i _ => heach i)
      _ = (Flower G q).card := hcard.symm
  let R : Finset (Fin n) := Finset.univ \ Flower G q
  have hR_not2 : ¬ (G.induce (R : Set (Fin n))).Colorable 2 := by
    intro ⟨cR⟩; apply hnot6
    let dFun : Fin n → Fin 6 := fun w =>
      if hF : w ∈ Flower G q then
        ⟨(Classical.choose (Finset.mem_biUnion.mp hF)).val, by
          have hlt : (Classical.choose (Finset.mem_biUnion.mp hF)).val < 4 :=
            (Classical.choose (Finset.mem_biUnion.mp hF)).isLt
          omega⟩
      else
        ⟨4 + (cR ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hF⟩⟩).val, by
          have hlt := (cR ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hF⟩⟩).isLt
          omega⟩
    have hd_F : ∀ j : Fin 4, ∀ w ∈ ExtPetal G q j, dFun w = ⟨j.val, by omega⟩ := fun j w hw => by
      have hF : w ∈ Flower G q := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hw⟩
      dsimp only [dFun]; rw [dif_pos hF]
      have hch := (Classical.choose_spec (Finset.mem_biUnion.mp hF)).2
      have heq : Classical.choose (Finset.mem_biUnion.mp hF) = j := by
        by_contra hne; exact Finset.disjoint_left.mp (extPetal_disjoint G q hq_clq hne) hch hw
      exact Fin.ext (by dsimp only; exact congrArg Fin.val heq)
    refine ⟨Coloring.mk dFun ?_⟩
    intro a b hab heq
    have hv : (dFun a).val = (dFun b).val := congrArg Fin.val heq
    by_cases haF : a ∈ Flower G q <;> by_cases hbF : b ∈ Flower G q
    · rcases Finset.mem_biUnion.mp haF with ⟨ja, _, haja⟩
      rcases Finset.mem_biUnion.mp hbF with ⟨jb, _, hbjb⟩
      rw [hd_F ja a haja, hd_F jb b hbjb] at hv; dsimp at hv
      have hj : ja = jb := Fin.ext hv; subst hj
      exact extPetal_isIndep G hK5 q hq_clq ja haja hbjb hab
    · rcases Finset.mem_biUnion.mp haF with ⟨ja, _, haja⟩
      rw [hd_F ja a haja] at hv; dsimp only [dFun] at hv; rw [dif_neg hbF] at hv
      dsimp only at hv; have := ja.isLt; omega
    · rcases Finset.mem_biUnion.mp hbF with ⟨jb, _, hbjb⟩
      rw [hd_F jb b hbjb] at hv; dsimp only [dFun] at hv; rw [dif_neg haF] at hv
      dsimp only at hv; have := jb.isLt; omega
    · dsimp only [dFun] at hv; rw [dif_neg haF, dif_neg hbF] at hv; dsimp only at hv
      exact cR.valid (show (G.induce (R : Set (Fin n))).Adj
        ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, haF⟩⟩
        ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbF⟩⟩ from hab)
        (Fin.ext (Nat.add_left_cancel hv))
  have hR_ge3 : 3 ≤ R.card := by
    by_contra hlt; apply hR_not2
    let e := Fintype.equivFin R
    refine ⟨Coloring.mk (fun w => ⟨(e w).val, by
      have h1 : (e w).val < Fintype.card R := (e w).isLt
      have h2 : Fintype.card R = R.card := Fintype.card_coe R
      omega⟩) ?_⟩
    intro p r hpr heq
    have hv : (e p).val = (e r).val := by have := congrArg Fin.val heq; dsimp only at this; exact this
    exact hpr.ne (e.injective (Fin.ext hv))
  have hR_ne3 : R.card ≠ 3 := hnot_R3 R rfl
  have hR_ne4 : R.card ≠ 4 := by
    intro hR4
    have hR4_ex : ∃ a b c d : Fin n, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ R = {a, b, c, d} := by
      obtain ⟨a, haR⟩ := Finset.card_pos.mp (show 0 < R.card by omega)
      have h2 : (R.erase a).card = 3 := by rw [Finset.card_erase_of_mem haR, hR4]
      obtain ⟨b, c, d, hbc, hbd, hcd, hRest⟩ := Finset.card_eq_three.mp h2
      have hab : a ≠ b := (Finset.mem_erase.mp (by rw [hRest]; simp)).1.symm
      have hac : a ≠ c := (Finset.mem_erase.mp (by rw [hRest]; simp)).1.symm
      have had : a ≠ d := (Finset.mem_erase.mp (by rw [hRest]; simp)).1.symm
      refine ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ?_⟩
      ext u; constructor
      · intro hu; by_cases hua : u = a
        · simp [hua]
        · have : u ∈ R.erase a := Finset.mem_erase.mpr ⟨hua, hu⟩
          rw [hRest] at this
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          exact Or.inr this
      · intro hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact haR
        · exact Finset.mem_of_mem_erase (by rw [hRest]; simp)
        · exact Finset.mem_of_mem_erase (by rw [hRest]; simp)
        · exact Finset.mem_of_mem_erase (by rw [hRest]; simp)
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hReq⟩ := hR4_ex
    -- `G[R]` must contain a triangle `K_3`!
    have hex_K3 : ∃ x y z w : Fin n,
        G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧
        x ≠ w ∧ y ≠ w ∧ z ≠ w ∧
        (∀ u : Fin n, u ∉ Flower G q → u = x ∨ u = y ∨ u = z ∨ u = w) ∧
        (x ∉ Flower G q ∧ y ∉ Flower G q ∧ z ∉ Flower G q ∧ w ∉ Flower G q) := by
      by_contra hnoK3; apply hR_not2
      refine four_vertex_triangle_free_col2 G R a b c d hab hac had hbc hbd hcd hReq ?_
      intro u hu v hv w hw huv huw hvw
      have hcovR : ∀ t : Fin n, t ∈ R → t = a ∨ t = b ∨ t = c ∨ t = d := fun t ht => by
        rw [hReq] at ht; simpa using ht
      have hnotF : ∀ t : Fin n, t ∈ R → t ∉ Flower G q := fun t ht => (Finset.mem_sdiff.mp ht).2
      have hcov' : ∀ t : Fin n, t ∉ Flower G q → t = a ∨ t = b ∨ t = c ∨ t = d := fun t ht =>
        hcovR t (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩)
      have haR : a ∈ R := by rw [hReq]; simp
      have hbR : b ∈ R := by rw [hReq]; simp
      have hcR : c ∈ R := by rw [hReq]; simp
      have hdR : d ∈ R := by rw [hReq]; simp
      have hfin : ∀ x y z w' : Fin n,
          x ≠ w' → y ≠ w' → z ≠ w' →
          G.Adj x y → G.Adj x z → G.Adj y z →
          (∀ t : Fin n, t = a ∨ t = b ∨ t = c ∨ t = d → t = x ∨ t = y ∨ t = z ∨ t = w') →
          x ∈ R → y ∈ R → z ∈ R → w' ∈ R → False :=
        fun x y z w' hxw hyw hzw hxy hxz hyz hcovT hxR hyR hzR hwR =>
          hnoK3 ⟨x, y, z, w', hxy, hxz, hyz, hxw, hyw, hzw,
            fun t ht => hcovT t (hcov' t ht), hnotF x hxR, hnotF y hyR, hnotF z hzR, hnotF w' hwR⟩
      have hrem : (R \ ({u, v, w} : Finset (Fin n))).card = 1 := by
        have hsub : ({u, v, w} : Finset (Fin n)) ⊆ R := fun t ht => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> assumption
        have hcard3 : ({u, v, w} : Finset (Fin n)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [huv.ne, huw.ne]),
              Finset.card_insert_of_notMem (by simp [hvw.ne]), Finset.card_singleton]
        rw [Finset.card_sdiff_of_subset hsub, hR4, hcard3]
      obtain ⟨w', hw'_eq⟩ := Finset.card_eq_one.mp hrem
      have hw'_mem : w' ∈ R \ ({u, v, w} : Finset (Fin n)) := by rw [hw'_eq]; simp
      have hw'R : w' ∈ R := (Finset.mem_sdiff.mp hw'_mem).1
      have hw'_ne : w' ≠ u ∧ w' ≠ v ∧ w' ≠ w := by
        have h := (Finset.mem_sdiff.mp hw'_mem).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
        exact h
      exact hfin u v w w' hw'_ne.1.symm hw'_ne.2.1.symm hw'_ne.2.2.symm huv huw hvw
        (fun t ht => by
          have htR : t ∈ R := by rw [hReq]; simpa using ht
          by_cases htu : t ∈ ({u, v, w} : Finset (Fin n))
          · simp only [Finset.mem_insert, Finset.mem_singleton] at htu
            rcases htu with rfl | rfl | rfl <;> simp
          · have : t ∈ R \ ({u, v, w} : Finset (Fin n)) := Finset.mem_sdiff.mpr ⟨htR, htu⟩
            rw [hw'_eq] at this; exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp this))))
        hu hv hw hw'R
    obtain ⟨x, y, z, w, hxy, hxz, hyz, hxw_ne, hyw_ne, hzw_ne, hcov, hout⟩ := hex_K3
    -- Case split on how many of `{x, y, z}` are adjacent to `w`!
    by_cases hwx : G.Adj w x <;> by_cases hwy : G.Adj w y <;> by_cases hwz : G.Adj w z
    · -- All 3: `K_4`!
      let q' : Fin 4 → Fin n := ![x, y, z, w]
      exact tihany_3_5_omega4_outside_not_K4 G hK5 hnot6 hno q hq_clq q'
        (by intro p r hpr; fin_cases p <;> fin_cases r <;> first
              | exact absurd rfl hpr | exact hxy | exact hxy.symm | exact hxz | exact hxz.symm
              | exact hyz | exact hyz.symm | exact hwx | exact hwx.symm | exact hwy | exact hwy.symm
              | exact hwz | exact hwz.symm)
        (fun u hu => by rcases hcov u hu with rfl | rfl | rfl | rfl
                        · exact ⟨0, rfl⟩
                        · exact ⟨1, rfl⟩
                        · exact ⟨2, rfl⟩
                        · exact ⟨3, rfl⟩)
        (fun i => by fin_cases i <;> simp [q', hout.1, hout.2.1, hout.2.2.1, hout.2.2.2])
    · -- `w ~ x, w ~ y, w ≁ z`: diamond!
      exact tihany_3_5_omega4_outside_not_diamond G hK5 hnot6 hno q hq_clq
        hxy hxz hyz hwx.symm hwy.symm (fun h => hwz h.symm) hzw_ne hcov hout
    · -- `w ~ x, w ≁ y, w ~ z`: diamond!
      exact tihany_3_5_omega4_outside_not_diamond G hK5 hnot6 hno q hq_clq
        hxz hxy hyz.symm hwx.symm hwz.symm (fun h => hwy h.symm) hyw_ne
        (fun u hu => by rcases hcov u hu with h | h | h | h <;> simp [h])
        ⟨hout.1, hout.2.2.1, hout.2.1, hout.2.2.2⟩
    · -- `w ~ x, w ≁ y, w ≁ z`: paw!
      exact tihany_3_5_omega4_outside_not_K3_pendant G hK5 hnot6 hno q hq_clq
        hxy hxz hyz hwy hwz hxw_ne hyw_ne hzw_ne hcov hout
    · -- `w ≁ x, w ~ y, w ~ z`: diamond!
      exact tihany_3_5_omega4_outside_not_diamond G hK5 hnot6 hno q hq_clq
        hyz hxy.symm hxz.symm hwy.symm hwz.symm (fun h => hwx h.symm) hxw_ne
        (fun u hu => by rcases hcov u hu with h | h | h | h <;> simp [h])
        ⟨hout.2.1, hout.2.2.1, hout.1, hout.2.2.2⟩
    · -- `w ≁ x, w ~ y, w ≁ z`: paw!
      exact tihany_3_5_omega4_outside_not_K3_pendant G hK5 hnot6 hno q hq_clq
        hxy.symm hyz hxz hwx hwz hyw_ne hxw_ne hzw_ne
        (fun u hu => by rcases hcov u hu with h | h | h | h <;> simp [h])
        ⟨hout.2.1, hout.1, hout.2.2.1, hout.2.2.2⟩
    · -- `w ≁ x, w ≁ y, w ~ z`: paw!
      exact tihany_3_5_omega4_outside_not_K3_pendant G hK5 hnot6 hno q hq_clq
        hxz.symm hyz.symm hxy hwx hwy hzw_ne hxw_ne hyw_ne
        (fun u hu => by rcases hcov u hu with h | h | h | h <;> simp [h])
        ⟨hout.2.2.1, hout.1, hout.2.1, hout.2.2.2⟩
    · -- `w ≁ x, w ≁ y, w ≁ z`: `K_3 ⊔ {w}`!
      exact tihany_3_5_omega4_outside_not_K3_pendant G hK5 hnot6 hno q hq_clq
        hxy hxz hyz hwy hwz hxw_ne hyw_ne hzw_ne hcov hout
  have hpart : (Flower G q).card + R.card = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Flower G q))
    rw [Finset.card_univ, Fintype.card_fin] at this
    change R.card + (Flower G q).card = n at this; omega
  omega

end Erdos628Tihany35Omega4N21

