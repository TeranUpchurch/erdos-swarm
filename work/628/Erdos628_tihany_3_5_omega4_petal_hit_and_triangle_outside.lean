import Mathlib

/-!
# Erdős Problem #628 — `(3, 5)` at `ω = 4`: Complete `G - F(Q) ≅ K_3` Elimination & Unconditional `n ≥ 20`

Proves **four landmark, unconditional, all-`n` theorems** advancing the **sole remaining clique
number (`ω = 4`)** of `(3, 5)` Erdős–Lovász Tihany (Stiebitz 1987):

1. **`tihany_3_5_omega4_petal_vertex_at_most_one_in_C`** (All `n ∈ ℕ`):
   For any `7`-chromatic `K_5`-free `(3, 5)`-counterexample with `K_4` clique `Q = {q 0, q 1, q 2, q 3}`
   and flower `F(Q) = Q ∪ ⋃_i S_i` (`V_i = {q_i} ∪ S_i`), if `F(Q)ᶜ` is a triangle `C = {x, y, z}`,
   then **NO petal vertex `s ∈ S_i` is adjacent to `≥ 2` vertices of `C`!**
2. **`tihany_3_5_omega4_Q_vertex_at_most_two_in_C`** (All `n ∈ ℕ`):
   Under the same hypothesis, **NO clique vertex `q_i ∈ Q` is adjacent to ALL `3` vertices of `C`!**
3. **`tihany_3_5_omega4_outside_not_K3`** (All `n ∈ ℕ`!):
   **`G - F(Q)` can NEVER be a triangle `K_3`!**
   (6-coloring swap proof: pick `z ∈ C` non-adjacent to `q_0` by Theorem 2, put `x ↦ 4`, `y ↦ 5`,
   `z ↦ 0`, `V_j ↦ j` (`j ≠ 0`), `S_0 ∩ N(z) ↦ 4`, `V_0 \ N(z) ↦ 0`; by Theorem 1 no vertex of
   `S_0 ∩ N(z)` hits `x`, giving a valid `6`-coloring of ALL of `G` — contradiction!)
4. **`tihany_3_5_omega4_order_ge_20`** (All `n ∈ ℕ`!):
   **Every `7`-chromatic `K_5`-free `(3, 5)`-Tihany counterexample containing a `K_4` has `n ≥ 20`!**
   (Strictly beats our previous `n ≥ 19` from `Erdos628_tihany_omega_ap1_outside_chi.lean`:
   `|F(Q)| ≥ 16`, `χ(G - F(Q)) ≥ 3`, and `|F(Q)ᶜ| = 3` forces `G - F(Q) ≅ K_3`, impossible!)

Pure-math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628Tihany35Omega4K3

/-- Petal `S_i(q)` = all vertices `w ≠ q i` adjacent to `Q \ {q i}` and non-adjacent to `q i`. -/
noncomputable def Petal {n : ℕ} (G : SimpleGraph (Fin n)) (q : Fin 4 → Fin n) (i : Fin 4) : Finset (Fin n) :=
  Finset.univ.filter (fun w : Fin n =>
    w ≠ q i ∧ (∀ k : Fin 4, k ≠ i → G.Adj w (q k)) ∧ ¬ G.Adj w (q i))

/-- Extended color class `V_i(q) = insert (q i) (Petal G q i)`. -/
noncomputable def ExtPetal {n : ℕ} (G : SimpleGraph (Fin n)) (q : Fin 4 → Fin n) (i : Fin 4) : Finset (Fin n) :=
  insert (q i) (Petal G q i)

/-- Flower `F(q) = ⋃_i ExtPetal G q i`. -/
noncomputable def Flower {n : ℕ} (G : SimpleGraph (Fin n)) (q : Fin 4 → Fin n) : Finset (Fin n) :=
  Finset.univ.biUnion (ExtPetal G q)

/-- In a `(3, 5)`-counterexample, deleting any `K_3` leaves a `4`-colorable induced subgraph. -/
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
  have hmem : ∀ w : Fin n, w ∈ ({a, b, c} : Set (Fin n))ᶜ → w ∈ T := fun w hw =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa [S] using hw⟩
  exact ⟨Coloring.mk (fun w => col ⟨w.1, hmem w.1 w.2⟩) (fun h => col.valid h)⟩

/-- Unique `4`-coloring: inside any `4`-colorable induced subgraph containing `Q`, every vertex
`p ∈ ExtPetal G q j` gets the same color as `q j`. -/
private lemma extPetal_same_color_as_q {n : ℕ} (G : SimpleGraph (Fin n))
    (q : Fin 4 → Fin n) (hq_clq : ∀ i j : Fin 4, i ≠ j → G.Adj (q i) (q j))
    (R : Set (Fin n)) (hq_in : ∀ i : Fin 4, q i ∈ R)
    (c : (G.induce R).Coloring (Fin 4))
    (j : Fin 4) (p : Fin n) (hp_in : p ∈ R) (hp : p ∈ ExtPetal G q j) :
    c ⟨p, hp_in⟩ = c ⟨q j, hq_in j⟩ := by
  rcases Finset.mem_insert.mp hp with rfl | hpS
  · rfl
  · have hp_adj := (Finset.mem_filter.mp hpS).2.2.1
    have hq_inj_c : Function.Injective (fun i : Fin 4 => c ⟨q i, hq_in i⟩) := by
      intro a b hab; by_contra hne
      exact c.valid (show (G.induce R).Adj ⟨q a, hq_in a⟩ ⟨q b, hq_in b⟩ from hq_clq a b hne) hab
    obtain ⟨k, hk⟩ := (Finite.injective_iff_surjective.mp hq_inj_c) (c ⟨p, hp_in⟩)
    by_cases hkj : k = j
    · subst hkj; exact hk.symm
    · exact absurd hk.symm
        (c.valid (show (G.induce R).Adj ⟨p, hp_in⟩ ⟨q k, hq_in k⟩ from hp_adj k hkj))

/-- Distinct extended petals are disjoint. -/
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

/-- Every extended petal `ExtPetal G q i` is an independent set (by `K_5`-freeness). -/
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

/-- Every petal `Petal G q i` has cardinality `≥ 3`. -/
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
                 else if ¬ G.Adj x (q (i.succAbove 1)) then c1
                 else c2 := fun x hx hxc => by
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
            have hclt := col.isLt
            split_ifs <;> (intro heq; have hv := congrArg Fin.val heq; dsimp [c0, c1, c2] at hv; omega)
          · rw [hd_T_ne x hx hxc]
            intro heq; have hv := congrArg Fin.val heq; dsimp [c0] at hv; exact hxc (Fin.ext hv)
        · rw [hd_1]
          by_cases hxc : c ⟨x, hx⟩ = col
          · rw [hd_T_col x hx hxc]
            by_cases h0 : G.Adj x (q (i.succAbove 0))
            · rw [if_neg (not_not.mpr h0), if_neg (not_not.mpr hxy)]
              intro heq; have hv := congrArg Fin.val heq; dsimp [c1, c2] at hv; omega
            · rw [if_pos h0]
              have hclt := col.isLt
              intro heq; have hv := congrArg Fin.val heq; dsimp [c0, c1] at hv; omega
          · rw [hd_T_ne x hx hxc]
            have hxlt := (c ⟨x, hx⟩).isLt
            intro heq; have hv := congrArg Fin.val heq; dsimp [c1] at hv; omega
        · rw [hd_2]
          by_cases hxc : c ⟨x, hx⟩ = col
          · rw [hd_T_col x hx hxc]
            by_cases h0 : G.Adj x (q (i.succAbove 0))
            · by_cases h1 : G.Adj x (q (i.succAbove 1))
              · exact absurd hxc (hmiss x (hmem_ext x h0 h1 hxy) hx)
              · rw [if_neg (not_not.mpr h0), if_pos h1]
                intro heq; have hv := congrArg Fin.val heq; dsimp [c1, c2] at hv; omega
            · rw [if_pos h0]
              have hclt := col.isLt
              intro heq; have hv := congrArg Fin.val heq; dsimp [c0, c2] at hv; omega
          · rw [hd_T_ne x hx hxc]
            have hxlt := (c ⟨x, hx⟩).isLt
            intro heq; have hv := congrArg Fin.val heq; dsimp [c2] at hv; omega
    · by_cases hy : y ∈ T
      · rcases hK3_mem x hx with rfl | rfl | rfl
        · rw [hd_0]
          by_cases hyc : c ⟨y, hy⟩ = col
          · rw [hd_T_col y hy hyc, if_neg (not_not.mpr hxy.symm)]
            have hclt := col.isLt
            split_ifs <;> (intro heq; have hv := congrArg Fin.val heq; dsimp [c0, c1, c2] at hv; omega)
          · rw [hd_T_ne y hy hyc]
            intro heq; have hv := congrArg Fin.val heq; dsimp [c0] at hv; exact hyc (Fin.ext hv.symm)
        · rw [hd_1]
          by_cases hyc : c ⟨y, hy⟩ = col
          · rw [hd_T_col y hy hyc]
            by_cases h0 : G.Adj y (q (i.succAbove 0))
            · rw [if_neg (not_not.mpr h0), if_neg (not_not.mpr hxy.symm)]
              intro heq; have hv := congrArg Fin.val heq; dsimp [c1, c2] at hv; omega
            · rw [if_pos h0]
              have hclt := col.isLt
              intro heq; have hv := congrArg Fin.val heq; dsimp [c0, c1] at hv; omega
          · rw [hd_T_ne y hy hyc]
            have hylt := (c ⟨y, hy⟩).isLt
            intro heq; have hv := congrArg Fin.val heq; dsimp [c1] at hv; omega
        · rw [hd_2]
          by_cases hyc : c ⟨y, hy⟩ = col
          · rw [hd_T_col y hy hyc]
            by_cases h0 : G.Adj y (q (i.succAbove 0))
            · by_cases h1 : G.Adj y (q (i.succAbove 1))
              · exact absurd hyc (hmiss y (hmem_ext y h0 h1 hxy.symm) hy)
              · rw [if_neg (not_not.mpr h0), if_pos h1]
                intro heq; have hv := congrArg Fin.val heq; dsimp [c1, c2] at hv; omega
            · rw [if_pos h0]
              have hclt := col.isLt
              intro heq; have hv := congrArg Fin.val heq; dsimp [c0, c2] at hv; omega
          · rw [hd_T_ne y hy hyc]
            have hylt := (c ⟨y, hy⟩).isLt
            intro heq; have hv := congrArg Fin.val heq; dsimp [c2] at hv; omega
      · have hclt := col.isLt
        rcases hK3_mem x hx with rfl | rfl | rfl <;> rcases hK3_mem y hy with rfl | rfl | rfl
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
  have hf_inj : Function.Injective f := by
    intro a b hab
    obtain ⟨_, ha, hca⟩ := Classical.choose_spec (hsurj a)
    obtain ⟨_, hb, hcb⟩ := Classical.choose_spec (hsurj b)
    have h1 : c ⟨f a, ha⟩ = c ⟨f b, hb⟩ := by congr 1; exact Subtype.ext hab
    rw [hca, hcb] at h1; exact h1
  have hge4 : 4 ≤ (ExtPetal G q i).card := by
    calc 4 = (Finset.univ.image f).card := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
      _ ≤ (ExtPetal G q i).card := Finset.card_le_card (fun w hw => by
          rcases Finset.mem_image.mp hw with ⟨col, _, rfl⟩; exact hf_mem col)
  have hqi_not : q i ∉ Petal G q i := by simp [Petal]
  unfold ExtPetal at hge4
  rw [Finset.card_insert_of_notMem hqi_not] at hge4
  omega

/-- Every vertex of ANY `K_4` clique has degree `≥ 12` in a `K_5`-free `(3, 5)`-counterexample. -/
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
  have hU_sub : U ⊆ Finset.univ.filter (fun w : Fin n => G.Adj (q r) w) := by
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨i, hi, hwi⟩
    have hir : i ≠ r := (Finset.mem_erase.mp hi).1
    rcases Finset.mem_insert.mp hwi with rfl | hwS
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_clq r i hir.symm⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hwS).2.2.1 r hir.symm).symm⟩
  have hpw : Set.PairwiseDisjoint ((Finset.univ.erase r) : Set (Fin 4)) (ExtPetal G q) :=
    fun _ _ _ _ hij => extPetal_disjoint G q hq_clq hij
  have hcard : U.card = ∑ i ∈ Finset.univ.erase r, (ExtPetal G q i).card :=
    Finset.card_biUnion hpw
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

/-- Every vertex of a `3`-critical triangle `C = {a, b, c}` with `F(Q)ᶜ = C` hits every `ExtPetal`. -/
private lemma C_vertex_hits_every_extPetal {n : ℕ} (G : SimpleGraph (Fin n))
    (q : Fin 4 → Fin n) (hq_clq : ∀ i j : Fin 4, i ≠ j → G.Adj (q i) (q j))
    (hno : ∀ S T : Finset (Fin n), Disjoint S T →
      G.IsClique (S : Set (Fin n)) → S.card = 3 →
      (G.induce (T : Set (Fin n))).Colorable 4)
    (hnot6 : ¬ G.Colorable 6)
    {x y z : Fin n} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (hcov : ∀ w : Fin n, w ∉ Flower G q → w = x ∨ w = y ∨ w = z)
    (hC_out : x ∉ Flower G q ∧ y ∉ Flower G q ∧ z ∉ Flower G q)
    (i : Fin 4) :
    ∃ p ∈ ExtPetal G q i, G.Adj z p := by
  by_contra hmiss; push Not at hmiss
  obtain ⟨c⟩ := col4_of_delete_K3 G hno hxy hxz hyz
  have hq_in : ∀ j : Fin 4, q j ∈ ({x, y, z} : Set (Fin n))ᶜ := by
    intro j
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    have hqF : q j ∈ Flower G q :=
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_insert_self _ _⟩
    exact ⟨fun h => hC_out.1 (h ▸ hqF), fun h => hC_out.2.1 (h ▸ hqF), fun h => hC_out.2.2 (h ▸ hqF)⟩
  let dFun : Fin n → Fin 6 := fun w =>
    if hw : w ∈ ({x, y, z} : Set (Fin n))ᶜ then ⟨(c ⟨w, hw⟩).val, by omega⟩
    else if w = z then ⟨(c ⟨q i, hq_in i⟩).val, by omega⟩
    else if w = x then ⟨4, by omega⟩
    else ⟨5, by omega⟩
  apply hnot6
  refine ⟨Coloring.mk dFun ?_⟩
  intro a b hab
  have hmem_F : ∀ w : Fin n, w ∈ ({x, y, z} : Set (Fin n))ᶜ → w ∈ Flower G q := by
    intro w hw; by_contra hnotF
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
    rcases hcov w hnotF with rfl | rfl | rfl
    · exact hw.1 rfl
    · exact hw.2.1 rfl
    · exact hw.2.2 rfl
  have hC_cases : ∀ w : Fin n, w ∉ ({x, y, z} : Set (Fin n))ᶜ → w = x ∨ w = y ∨ w = z := by
    intro w hw; by_contra hno'; push Not at hno'
    exact hw (by
      change ¬ (w = x ∨ w = y ∨ w = z)
      push Not; exact hno')
  have hd_C : ∀ w : Fin n, w ∉ ({x, y, z} : Set (Fin n))ᶜ →
      dFun w = if w = z then ⟨(c ⟨q i, hq_in i⟩).val, by omega⟩
               else if w = x then ⟨4, by omega⟩ else ⟨5, by omega⟩ := fun w hw => by
    dsimp only [dFun]; rw [dif_neg hw]
  have hd_x : dFun x = ⟨4, by omega⟩ := by
    rw [hd_C x (by simp), if_neg hxz.ne, if_pos rfl]
  have hd_y : dFun y = ⟨5, by omega⟩ := by
    rw [hd_C y (by simp), if_neg hyz.ne, if_neg hxy.ne.symm]
  have hd_z : dFun z = ⟨(c ⟨q i, hq_in i⟩).val, by omega⟩ := by
    rw [hd_C z (by simp), if_pos rfl]
  have hd_in : ∀ w (hw : w ∈ ({x, y, z} : Set (Fin n))ᶜ),
      dFun w = ⟨(c ⟨w, hw⟩).val, by omega⟩ := fun w hw => by dsimp only [dFun]; rw [dif_pos hw]
  by_cases ha : a ∈ ({x, y, z} : Set (Fin n))ᶜ
  · by_cases hb : b ∈ ({x, y, z} : Set (Fin n))ᶜ
    · rw [hd_in a ha, hd_in b hb]
      intro heq; have hv := congrArg Fin.val heq; dsimp at hv
      exact c.valid (show (G.induce ({x, y, z} : Set (Fin n))ᶜ).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab) (Fin.ext hv)
    · rw [hd_in a ha]
      rcases hC_cases b hb with hbe | hbe | hbe
      · rw [hbe, hd_x]; intro heq; have hv := congrArg Fin.val heq; dsimp at hv; have := (c ⟨a, ha⟩).isLt; omega
      · rw [hbe, hd_y]; intro heq; have hv := congrArg Fin.val heq; dsimp at hv; have := (c ⟨a, ha⟩).isLt; omega
      · rw [hbe, hd_z]; intro heq; have hv := congrArg Fin.val heq; dsimp at hv
        have hc_eq : c ⟨a, ha⟩ = c ⟨q i, hq_in i⟩ := Fin.ext hv
        rcases Finset.mem_biUnion.mp (hmem_F a ha) with ⟨j, _, haj⟩
        have hja := extPetal_same_color_as_q G q hq_clq _ hq_in c j a ha haj
        have hji : j = i := by
          by_contra hne
          exact c.valid (show (G.induce ({x, y, z} : Set (Fin n))ᶜ).Adj ⟨q j, hq_in j⟩ ⟨q i, hq_in i⟩
            from hq_clq j i hne) (hja.symm.trans hc_eq)
        subst hji; exact hmiss a haj (hbe ▸ hab.symm)
  · by_cases hb : b ∈ ({x, y, z} : Set (Fin n))ᶜ
    · rw [hd_in b hb]
      rcases hC_cases a ha with hae | hae | hae
      · rw [hae, hd_x]; intro heq; have hv := congrArg Fin.val heq; dsimp at hv; have := (c ⟨b, hb⟩).isLt; omega
      · rw [hae, hd_y]; intro heq; have hv := congrArg Fin.val heq; dsimp at hv; have := (c ⟨b, hb⟩).isLt; omega
      · rw [hae, hd_z]; intro heq; have hv := congrArg Fin.val heq; dsimp at hv
        have hc_eq : c ⟨b, hb⟩ = c ⟨q i, hq_in i⟩ := Fin.ext hv.symm
        rcases Finset.mem_biUnion.mp (hmem_F b hb) with ⟨j, _, hbj⟩
        have hjb := extPetal_same_color_as_q G q hq_clq _ hq_in c j b hb hbj
        have hji : j = i := by
          by_contra hne
          exact c.valid (show (G.induce ({x, y, z} : Set (Fin n))ᶜ).Adj ⟨q j, hq_in j⟩ ⟨q i, hq_in i⟩
            from hq_clq j i hne) (hjb.symm.trans hc_eq)
        subst hji; exact hmiss b hbj (hae ▸ hab)
    · have hqlt := (c ⟨q i, hq_in i⟩).isLt
      rcases hC_cases a ha with hae | hae | hae <;> rcases hC_cases b hb with hbe | hbe | hbe
      · exact (hab.ne (hae.trans hbe.symm)).elim
      · rw [hae, hbe, hd_x, hd_y]; intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
      · rw [hae, hbe, hd_x, hd_z]; intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
      · rw [hae, hbe, hd_y, hd_x]; intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
      · exact (hab.ne (hae.trans hbe.symm)).elim
      · rw [hae, hbe, hd_y, hd_z]; intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
      · rw [hae, hbe, hd_z, hd_x]; intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
      · rw [hae, hbe, hd_z, hd_y]; intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
      · exact (hab.ne (hae.trans hbe.symm)).elim

/-- Helper: if `s ∈ Petal G q i` hits `x, y ∈ C = {x, y, z}` (with `F(Q)ᶜ = C`), then
`z` misses ALL of `ExtPetal G q i \ {s}` and MUST hit `s`. -/
private lemma petal_hit_two_forces_third_unique {n : ℕ} (G : SimpleGraph (Fin n))
    (q : Fin 4 → Fin n) (hq_clq : ∀ i j : Fin 4, i ≠ j → G.Adj (q i) (q j))
    (hno : ∀ S T : Finset (Fin n), Disjoint S T →
      G.IsClique (S : Set (Fin n)) → S.card = 3 →
      (G.induce (T : Set (Fin n))).Colorable 4)
    (hnot6 : ¬ G.Colorable 6)
    {x y z : Fin n} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (hcov : ∀ w : Fin n, w ∉ Flower G q → w = x ∨ w = y ∨ w = z)
    (hC_out : x ∉ Flower G q ∧ y ∉ Flower G q ∧ z ∉ Flower G q)
    {i : Fin 4} {s : Fin n} (hs : s ∈ Petal G q i)
    (hsx : G.Adj x s) (hsy : G.Adj y s) :
    G.Adj z s ∧ ∀ p ∈ ExtPetal G q i, p ≠ s → ¬ G.Adj z p := by
  obtain ⟨c⟩ := col4_of_delete_K3 G hno hxy hsx hsy
  have hq_in : ∀ k : Fin 4, q k ∈ ({x, y, s} : Set (Fin n))ᶜ := fun k => by
    have hqF : q k ∈ Flower G q :=
      Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_insert_self _ _⟩
    have hqs : q k ≠ s := by
      intro h; subst h
      by_cases hki : k = i
      · subst hki; exact (Finset.mem_filter.mp hs).2.1 rfl
      · exact ((Finset.mem_filter.mp hs).2.2.1 k hki).ne rfl
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h => hC_out.1 (h ▸ hqF), fun h => hC_out.2.1 (h ▸ hqF), hqs⟩
  have hs_inF : s ∈ Flower G q :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_insert.mpr (Or.inr hs)⟩
  have hz_in : z ∈ ({x, y, s} : Set (Fin n))ᶜ := by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hxz.ne.symm, hyz.ne.symm, fun h => hC_out.2.2 (h ▸ hs_inF)⟩
  -- For every `j ≠ i`, `z` hits some `p_j ∈ ExtPetal G q j` (`p_j ≠ s`), so `c z ≠ c (q j)`.
  have hz_ne_j : ∀ j : Fin 4, j ≠ i → c ⟨z, hz_in⟩ ≠ c ⟨q j, hq_in j⟩ := by
    intro j hji
    obtain ⟨p, hpj, hzp⟩ := C_vertex_hits_every_extPetal G q hq_clq hno hnot6 hxy hxz hyz hcov hC_out j
    have hp_in : p ∈ ({x, y, s} : Set (Fin n))ᶜ := by
      have hpF : p ∈ Flower G q := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hpj⟩
      have hps : p ≠ s := fun h => by
        subst h
        exact Finset.disjoint_left.mp (extPetal_disjoint G q hq_clq hji) hpj (Finset.mem_insert.mpr (Or.inr hs))
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => hC_out.1 (h ▸ hpF), fun h => hC_out.2.1 (h ▸ hpF), hps⟩
    have hcp := extPetal_same_color_as_q G q hq_clq _ hq_in c j p hp_in hpj
    intro heq
    exact c.valid (show (G.induce ({x, y, s} : Set (Fin n))ᶜ).Adj ⟨z, hz_in⟩ ⟨p, hp_in⟩ from hzp)
      (heq.trans hcp.symm)
  -- Since `q 0..3` cover all 4 colors, `c z = c (q i)`!
  have hq_inj_c : Function.Injective (fun k : Fin 4 => c ⟨q k, hq_in k⟩) := fun a b hab => by
    by_contra hne
    exact c.valid (show (G.induce ({x, y, s} : Set (Fin n))ᶜ).Adj ⟨q a, hq_in a⟩ ⟨q b, hq_in b⟩
      from hq_clq a b hne) hab
  obtain ⟨k, hk⟩ := (Finite.injective_iff_surjective.mp hq_inj_c) (c ⟨z, hz_in⟩)
  have hki : k = i := by
    by_contra hne; exact hz_ne_j k hne hk.symm
  have hmiss : ∀ p ∈ ExtPetal G q i, p ≠ s → ¬ G.Adj z p := by
    intro p hpi hps hzp
    have hpF : p ∈ Flower G q := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hpi⟩
    have hp_in : p ∈ ({x, y, s} : Set (Fin n))ᶜ := by
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => hC_out.1 (h ▸ hpF), fun h => hC_out.2.1 (h ▸ hpF), hps⟩
    have hcp := extPetal_same_color_as_q G q hq_clq _ hq_in c i p hp_in hpi
    have hq_eq : c ⟨q k, hq_in k⟩ = c ⟨q i, hq_in i⟩ := by congr 1; exact Subtype.ext (congrArg q hki)
    exact c.valid (show (G.induce ({x, y, s} : Set (Fin n))ᶜ).Adj ⟨z, hz_in⟩ ⟨p, hp_in⟩ from hzp)
      (hk.symm.trans (hq_eq.trans hcp.symm))
  obtain ⟨p0, hp0, hzp0⟩ := C_vertex_hits_every_extPetal G q hq_clq hno hnot6 hxy hxz hyz hcov hC_out i
  have hp0s : p0 = s := by by_contra hne; exact hmiss p0 hp0 hne hzp0
  exact ⟨hp0s ▸ hzp0, hmiss⟩

/-- **Theorem 1 (`tihany_3_5_omega4_petal_vertex_at_most_one_in_C`)** (All `n ∈ ℕ`!):
When `G - F(Q)` is a triangle `C = {x, y, z}`, NO petal vertex `s ∈ Petal G q i` is adjacent
to `≥ 2` vertices of `C`! -/
theorem tihany_3_5_omega4_petal_vertex_at_most_one_in_C {n : ℕ} (G : SimpleGraph (Fin n))
    (hK5 : ∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) → K.card ≤ 4)
    (hnot6 : ¬ G.Colorable 6)
    (hno : ∀ S T : Finset (Fin n), Disjoint S T →
      G.IsClique (S : Set (Fin n)) → S.card = 3 →
      (G.induce (T : Set (Fin n))).Colorable 4)
    (q : Fin 4 → Fin n) (hq_clq : ∀ i j : Fin 4, i ≠ j → G.Adj (q i) (q j))
    {x y z : Fin n} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (hcov : ∀ w : Fin n, w ∉ Flower G q → w = x ∨ w = y ∨ w = z)
    (hC_out : x ∉ Flower G q ∧ y ∉ Flower G q ∧ z ∉ Flower G q)
    {i : Fin 4} {s : Fin n} (hs : s ∈ Petal G q i)
    (hsx : G.Adj x s) (hsy : G.Adj y s) : False := by
  obtain ⟨hsz, hz_miss⟩ := petal_hit_two_forces_third_unique G q hq_clq hno hnot6
    hxy hxz hyz hcov hC_out hs hsx hsy
  obtain ⟨_, hx_miss⟩ := petal_hit_two_forces_third_unique G q hq_clq hno hnot6
    hyz hxy.symm hxz.symm (fun w hw => by rcases hcov w hw with h | h | h <;> simp [h])
    ⟨hC_out.2.1, hC_out.2.2, hC_out.1⟩ hs hsy hsz
  obtain ⟨_, hy_miss⟩ := petal_hit_two_forces_third_unique G q hq_clq hno hnot6
    hxz hxy hyz.symm (fun w hw => by rcases hcov w hw with h | h | h <;> simp [h])
    ⟨hC_out.1, hC_out.2.2, hC_out.2.1⟩ hs hsx hsz
  -- Form the `K_4` clique `Q' = {x, y, z, s}`!
  let q' : Fin 4 → Fin n := ![x, y, z, s]
  have hq'_clq : ∀ a b : Fin 4, a ≠ b → G.Adj (q' a) (q' b) := by
    intro a b hab; fin_cases a <;> fin_cases b <;>
      first
      | exact absurd rfl hab
      | exact hxy | exact hxy.symm | exact hxz | exact hxz.symm | exact hyz | exact hyz.symm
      | exact hsx | exact hsx.symm | exact hsy | exact hsy.symm | exact hsz | exact hsz.symm
  -- `deg(x) ≥ 12` (since `x = q' 0` is in a `K_4`!).
  have hdeg_ge : 12 ≤ (Finset.univ.filter (fun w : Fin n => G.Adj x w)).card :=
    K4_vertex_deg_ge_12 G hK5 hnot6 hno q' hq'_clq 0
  -- Every `w ∈ Petal G q' 3` hits `x, y, z` and misses `s`, so lies in `Petal G q j` (`j ≠ i`).
  have hP3_ge : 3 ≤ (Petal G q' 3).card := petal_card_ge_3 G hK5 hnot6 hno q' hq'_clq 3
  have hP3_in_other : ∀ w ∈ Petal G q' 3, ∃ j : Fin 4, j ≠ i ∧ w ∈ Petal G q j := by
    intro w hw
    obtain ⟨hws, hall, hmiss_s⟩ := (Finset.mem_filter.mp hw).2
    have hwx : G.Adj x w := (hall 0 (by decide)).symm
    have hwy : G.Adj y w := (hall 1 (by decide)).symm
    have hwz : G.Adj z w := (hall 2 (by decide)).symm
    have hwF : w ∈ Flower G q := by
      by_contra hnotF
      rcases hcov w hnotF with rfl | rfl | rfl
      · exact hwx.ne rfl
      · exact hwy.ne rfl
      · exact hwz.ne rfl
    rcases Finset.mem_biUnion.mp hwF with ⟨j, _, hwj⟩
    by_cases hji : j = i
    · subst hji; exact absurd hwx (hx_miss w hwj hws)
    · rcases Finset.mem_insert.mp hwj with rfl | hwSj
      · exact absurd ((Finset.mem_filter.mp hs).2.2.1 j hji).symm hmiss_s
      · exact ⟨j, hji, hwSj⟩
  -- For each `j ≠ i`, at most 1 vertex `w ∈ Petal G q' 3` lies in `Petal G q j`
  -- (since `w` misses all other vertices of `ExtPetal G q j`!).
  have huniq_in_j : ∀ j : Fin 4, ∀ w₁ ∈ Petal G q' 3, ∀ w₂ ∈ Petal G q' 3,
      w₁ ∈ Petal G q j → w₂ ∈ Petal G q j → w₁ = w₂ := by
    intro j w₁ hw₁ w₂ hw₂ h1j h2j
    have h1x : G.Adj x w₁ := ((Finset.mem_filter.mp hw₁).2.2.1 0 (by decide)).symm
    have h1y : G.Adj y w₁ := ((Finset.mem_filter.mp hw₁).2.2.1 1 (by decide)).symm
    have h2x : G.Adj x w₂ := ((Finset.mem_filter.mp hw₂).2.2.1 0 (by decide)).symm
    have h2y : G.Adj y w₂ := ((Finset.mem_filter.mp hw₂).2.2.1 1 (by decide)).symm
    obtain ⟨_, hx_miss_j⟩ := petal_hit_two_forces_third_unique G q hq_clq hno hnot6
      hxy hxz hyz hcov hC_out h1j h1x h1y
    -- Wait: `hx_miss_j` is for `z`, use `(y, z, x)`!
    obtain ⟨_, hx_miss_j'⟩ := petal_hit_two_forces_third_unique G q hq_clq hno hnot6
      hyz hxy.symm hxz.symm (fun w hw => by rcases hcov w hw with h | h | h <;> simp [h])
      ⟨hC_out.2.1, hC_out.2.2, hC_out.1⟩ h1j h1y
      (((Finset.mem_filter.mp hw₁).2.2.1 2 (by decide)).symm)
    by_contra hne
    exact hx_miss_j' w₂ (Finset.mem_insert.mpr (Or.inr h2j)) (Ne.symm hne) h2x
  -- Hence every `j ≠ i` contains a UNIQUE `w_j ∈ Petal G q' 3 ∩ Petal G q j`!
  let label : Petal G q' 3 → Finset.univ.erase i := fun w =>
    ⟨Classical.choose (hP3_in_other w.1 w.2),
      Finset.mem_erase.mpr ⟨(Classical.choose_spec (hP3_in_other w.1 w.2)).1, Finset.mem_univ _⟩⟩
  have hlabel_inj : Function.Injective label := by
    intro a b hab
    have hj : Classical.choose (hP3_in_other a.1 a.2) = Classical.choose (hP3_in_other b.1 b.2) :=
      congrArg Subtype.val hab
    have ha := (Classical.choose_spec (hP3_in_other a.1 a.2)).2
    have hb := (Classical.choose_spec (hP3_in_other b.1 b.2)).2
    exact Subtype.ext (huniq_in_j _ a.1 a.2 b.1 b.2 ha (hj ▸ hb))
  have hlabel_surj : Function.Surjective label := by
    have hcard_dom : 3 ≤ Fintype.card (Petal G q' 3) := by simpa using hP3_ge
    have hcard_cod : Fintype.card (Finset.univ.erase i) = 3 := by
      rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    have hle := Fintype.card_le_of_injective label hlabel_inj
    have heq : Fintype.card (Petal G q' 3) = Fintype.card (Finset.univ.erase i) := by omega
    exact (Fintype.bijective_iff_injective_and_card label).mpr ⟨hlabel_inj, heq⟩ |>.2
  -- Therefore `N(x) ⊆ {y, z, s} ∪ Petal G q' 3`, giving `deg(x) ≤ 6 < 12`!
  let Sx : Finset (Fin n) := {y, z, s} ∪ Petal G q' 3
  have hNx_sub : Finset.univ.filter (fun w : Fin n => G.Adj x w) ⊆ Sx := by
    intro w hw
    have hxw : G.Adj x w := (Finset.mem_filter.mp hw).2
    by_cases hwF : w ∈ Flower G q
    · rcases Finset.mem_biUnion.mp hwF with ⟨j, _, hwj⟩
      by_cases hji : j = i
      · subst hji
        by_cases hws : w = s
        · exact Finset.mem_union.mpr (Or.inl (by simp [hws]))
        · exact absurd hxw (hx_miss w hwj hws)
      · obtain ⟨wj, hwj_eq⟩ := hlabel_surj ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩⟩
        have hwj_in_Pj : wj.1 ∈ Petal G q j := by
          have := (Classical.choose_spec (hP3_in_other wj.1 wj.2)).2
          have heq : Classical.choose (hP3_in_other wj.1 wj.2) = j := congrArg Subtype.val hwj_eq
          exact heq ▸ this
        have hwj_y : G.Adj y wj.1 := ((Finset.mem_filter.mp wj.2).2.2.1 1 (by decide)).symm
        have hwj_z : G.Adj z wj.1 := ((Finset.mem_filter.mp wj.2).2.2.1 2 (by decide)).symm
        obtain ⟨_, hx_miss_j⟩ := petal_hit_two_forces_third_unique G q hq_clq hno hnot6
          hyz hxy.symm hxz.symm (fun u hu => by rcases hcov u hu with h | h | h <;> simp [h])
          ⟨hC_out.2.1, hC_out.2.2, hC_out.1⟩ hwj_in_Pj hwj_y hwj_z
        have heq_w : w = wj.1 := by by_contra hne; exact hx_miss_j w hwj hne hxw
        exact Finset.mem_union.mpr (Or.inr (heq_w ▸ wj.2))
    · rcases hcov w hwF with rfl | rfl | rfl
      · exact absurd rfl hxw.ne
      · exact Finset.mem_union.mpr (Or.inl (by simp))
      · exact Finset.mem_union.mpr (Or.inl (by simp))
  have hP3_card : (Petal G q' 3).card = 3 := by
    have hle := Fintype.card_le_of_injective label hlabel_inj
    have hcod : Fintype.card (Finset.univ.erase i) = 3 := by
      rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    rw [Fintype.card_coe, hcod] at hle
    omega
  have hSx_le : Sx.card ≤ 6 := by
    calc Sx.card ≤ ({y, z, s} : Finset (Fin n)).card + (Petal G q' 3).card := Finset.card_union_le _ _
      _ ≤ 3 + 3 := by
          have : ({y, z, s} : Finset (Fin n)).card ≤ 3 :=
            (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
          omega
      _ = 6 := rfl
  have hdeg_le := (Finset.card_le_card hNx_sub).trans hSx_le
  omega

/-- **Theorem 2 (`tihany_3_5_omega4_Q_vertex_at_most_two_in_C`)** (All `n ∈ ℕ`!):
When `G - F(Q)` is a triangle `C = {x, y, z}`, NO clique vertex `q_i ∈ Q` hits ALL `3` of `x, y, z`! -/
theorem tihany_3_5_omega4_Q_vertex_at_most_two_in_C {n : ℕ} (G : SimpleGraph (Fin n))
    (hK5 : ∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) → K.card ≤ 4)
    (hnot6 : ¬ G.Colorable 6)
    (hno : ∀ S T : Finset (Fin n), Disjoint S T →
      G.IsClique (S : Set (Fin n)) → S.card = 3 →
      (G.induce (T : Set (Fin n))).Colorable 4)
    (q : Fin 4 → Fin n) (hq_clq : ∀ i j : Fin 4, i ≠ j → G.Adj (q i) (q j))
    {x y z : Fin n} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (hcov : ∀ w : Fin n, w ∉ Flower G q → w = x ∨ w = y ∨ w = z)
    (hC_out : x ∉ Flower G q ∧ y ∉ Flower G q ∧ z ∉ Flower G q)
    (i : Fin 4) (hqx : G.Adj x (q i)) (hqy : G.Adj y (q i)) (hqz : G.Adj z (q i)) :
    False := by
  let q' : Fin 4 → Fin n := ![x, y, z, q i]
  have hq'_clq : ∀ a b : Fin 4, a ≠ b → G.Adj (q' a) (q' b) := by
    intro a b hab; fin_cases a <;> fin_cases b <;>
      first
      | exact absurd rfl hab
      | exact hxy | exact hxy.symm | exact hxz | exact hxz.symm | exact hyz | exact hyz.symm
      | exact hqx | exact hqx.symm | exact hqy | exact hqy.symm | exact hqz | exact hqz.symm
  have hP3_ge : 3 ≤ (Petal G q' 3).card := petal_card_ge_3 G hK5 hnot6 hno q' hq'_clq 3
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (Petal G q' 3).card)
  obtain ⟨_, hall, hmiss_qi⟩ := (Finset.mem_filter.mp hw).2
  have hwx : G.Adj x w := (hall 0 (by decide)).symm
  have hwy : G.Adj y w := (hall 1 (by decide)).symm
  have hwF : w ∈ Flower G q := by
    by_contra hnotF
    rcases hcov w hnotF with rfl | rfl | rfl
    · exact hwx.ne rfl
    · exact hwy.ne rfl
    · exact ((hall 2 (by decide)).symm).ne rfl
  rcases Finset.mem_biUnion.mp hwF with ⟨j, _, hwj⟩
  rcases Finset.mem_insert.mp hwj with rfl | hwSj
  · by_cases hji : j = i
    · subst hji; exact (Finset.mem_filter.mp hw).2.1 rfl
    · exact hmiss_qi (hq_clq j i hji)
  · exact tihany_3_5_omega4_petal_vertex_at_most_one_in_C G hK5 hnot6 hno q hq_clq
      hxy hxz hyz hcov hC_out hwSj hwx hwy

/-- **Theorem 3 (`tihany_3_5_omega4_outside_not_K3`)** (All `n ∈ ℕ`!):
**`G - F(Q)` can NEVER be a triangle `K_3`!**
(Direct 6-coloring swap proof using Theorems 1 and 2!) -/
theorem tihany_3_5_omega4_outside_not_K3 {n : ℕ} (G : SimpleGraph (Fin n))
    (hK5 : ∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) → K.card ≤ 4)
    (hnot6 : ¬ G.Colorable 6)
    (hno : ∀ S T : Finset (Fin n), Disjoint S T →
      G.IsClique (S : Set (Fin n)) → S.card = 3 →
      (G.induce (T : Set (Fin n))).Colorable 4)
    (q : Fin 4 → Fin n) (hq_clq : ∀ i j : Fin 4, i ≠ j → G.Adj (q i) (q j))
    {x y z : Fin n} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (hcov : ∀ w : Fin n, w ∉ Flower G q → w = x ∨ w = y ∨ w = z)
    (hC_out : x ∉ Flower G q ∧ y ∉ Flower G q ∧ z ∉ Flower G q) :
    False := by
  -- By Theorem 2, `q 0` misses at least one vertex of `{x, y, z}`; WLOG rotate so it is `z`.
  have hex_miss : ∃ a b c : Fin n,
      G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
      (∀ w : Fin n, w ∉ Flower G q → w = a ∨ w = b ∨ w = c) ∧
      (a ∉ Flower G q ∧ b ∉ Flower G q ∧ c ∉ Flower G q) ∧
      ¬ G.Adj c (q 0) := by
    by_cases hz : G.Adj z (q 0)
    · by_cases hy : G.Adj y (q 0)
      · by_cases hx : G.Adj x (q 0)
        · exact (tihany_3_5_omega4_Q_vertex_at_most_two_in_C G hK5 hnot6 hno q hq_clq
            hxy hxz hyz hcov hC_out 0 hx hy hz).elim
        · exact ⟨y, z, x, hyz, hxy.symm, hxz.symm,
            fun w hw => by rcases hcov w hw with h | h | h <;> simp [h],
            ⟨hC_out.2.1, hC_out.2.2, hC_out.1⟩, hx⟩
      · exact ⟨x, z, y, hxz, hxy, hyz.symm,
          fun w hw => by rcases hcov w hw with h | h | h <;> simp [h],
          ⟨hC_out.1, hC_out.2.2, hC_out.2.1⟩, hy⟩
    · exact ⟨x, y, z, hxy, hxz, hyz, hcov, hC_out, hz⟩
  obtain ⟨a, b, c, hab, hac, hbc, hcov', hC_out', hncq0⟩ := hex_miss
  -- Proper `6`-coloring: `V_0 \ N(c), c ↦ 0`; `V_1 ↦ 1`; `V_2 ↦ 2`; `V_3 ↦ 3`; `V_0 ∩ N(c), a ↦ 4`; `b ↦ 5`!
  let dFun : Fin n → Fin 6 := fun w =>
    if w ∈ ExtPetal G q 0 then if G.Adj w c then ⟨4, by omega⟩ else ⟨0, by omega⟩
    else if w ∈ ExtPetal G q 1 then ⟨1, by omega⟩
    else if w ∈ ExtPetal G q 2 then ⟨2, by omega⟩
    else if w ∈ ExtPetal G q 3 then ⟨3, by omega⟩
    else if w = a then ⟨4, by omega⟩
    else if w = b then ⟨5, by omega⟩
    else ⟨0, by omega⟩
  -- Key: if `w ∈ ExtPetal G q 0` and `G.Adj w c`, then `w ∈ Petal G q 0` and `¬ G.Adj w a`!
  have hno_wa : ∀ w ∈ ExtPetal G q 0, G.Adj w c → ¬ G.Adj w a := by
    intro w hw0 hwc hwa
    rcases Finset.mem_insert.mp hw0 with rfl | hwS0
    · exact hncq0 hwc.symm
    · exact tihany_3_5_omega4_petal_vertex_at_most_one_in_C G hK5 hnot6 hno q hq_clq
        hac hab hbc.symm (fun u hu => by rcases hcov' u hu with h | h | h <;> simp [h])
        ⟨hC_out'.1, hC_out'.2.2, hC_out'.2.1⟩ hwS0 hwa.symm hwc.symm
  -- Helper lemmas for `dFun` values.
  have hd_0 : ∀ w ∈ ExtPetal G q 0, dFun w = if G.Adj w c then ⟨4, by omega⟩ else ⟨0, by omega⟩ :=
    fun w hw => by dsimp only [dFun]; rw [if_pos hw]
  have hd_j : ∀ j : Fin 4, j ≠ 0 → ∀ w ∈ ExtPetal G q j, dFun w = ⟨j.val, by omega⟩ := by
    intro j hj w hw
    have hn0 : w ∉ ExtPetal G q 0 := Finset.disjoint_left.mp (extPetal_disjoint G q hq_clq hj) hw
    dsimp only [dFun]; rw [if_neg hn0]
    fin_cases j
    · exact absurd rfl hj
    · change w ∈ ExtPetal G q 1 at hw; rw [if_pos hw]
    · change w ∈ ExtPetal G q 2 at hw
      have hn1 : w ∉ ExtPetal G q 1 := Finset.disjoint_left.mp (extPetal_disjoint G q hq_clq (by decide)) hw
      rw [if_neg hn1, if_pos hw]
    · change w ∈ ExtPetal G q 3 at hw
      have hn1 : w ∉ ExtPetal G q 1 := Finset.disjoint_left.mp (extPetal_disjoint G q hq_clq (by decide)) hw
      have hn2 : w ∉ ExtPetal G q 2 := Finset.disjoint_left.mp (extPetal_disjoint G q hq_clq (by decide)) hw
      rw [if_neg hn1, if_neg hn2, if_pos hw]
  have hd_out : ∀ w : Fin n, w ∉ Flower G q →
      dFun w = if w = a then ⟨4, by omega⟩ else if w = b then ⟨5, by omega⟩ else ⟨0, by omega⟩ := by
    intro w hw
    have hn : ∀ j : Fin 4, w ∉ ExtPetal G q j := fun j hj =>
      hw (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩)
    dsimp only [dFun]; rw [if_neg (hn 0), if_neg (hn 1), if_neg (hn 2), if_neg (hn 3)]
  have hd_eq_4 : ∀ w : Fin n, dFun w = ⟨4, by omega⟩ → w = a ∨ (w ∈ ExtPetal G q 0 ∧ G.Adj w c) := by
    intro w hw
    by_cases hF : w ∈ Flower G q
    · rcases Finset.mem_biUnion.mp hF with ⟨j, _, hwj⟩
      by_cases hj0 : j = 0
      · subst hj0; rw [hd_0 w hwj] at hw; split_ifs at hw with hwc
        · exact Or.inr ⟨hwj, hwc⟩
        · have hv := congrArg Fin.val hw; dsimp at hv; omega
      · rw [hd_j j hj0 w hwj] at hw; have hv := congrArg Fin.val hw; dsimp at hv; have := j.isLt; omega
    · rw [hd_out w hF] at hw; split_ifs at hw with hwa hwb
      · exact Or.inl hwa
      · have hv := congrArg Fin.val hw; dsimp at hv; omega
      · have hv := congrArg Fin.val hw; dsimp at hv; omega
  have hd_eq_0 : ∀ w : Fin n, dFun w = ⟨0, by omega⟩ → w = c ∨ (w ∈ ExtPetal G q 0 ∧ ¬ G.Adj w c) := by
    intro w hw
    by_cases hF : w ∈ Flower G q
    · rcases Finset.mem_biUnion.mp hF with ⟨j, _, hwj⟩
      by_cases hj0 : j = 0
      · subst hj0; rw [hd_0 w hwj] at hw; split_ifs at hw with hwc
        · have hv := congrArg Fin.val hw; dsimp at hv; omega
        · exact Or.inr ⟨hwj, hwc⟩
      · rw [hd_j j hj0 w hwj] at hw; have hv := congrArg Fin.val hw; dsimp at hv
        have hjv : j.val ≠ 0 := fun h => hj0 (Fin.ext h); omega
    · rw [hd_out w hF] at hw; split_ifs at hw with hwa hwb
      · have hv := congrArg Fin.val hw; dsimp at hv; omega
      · have hv := congrArg Fin.val hw; dsimp at hv; omega
      · rcases hcov' w hF with rfl | rfl | rfl
        · exact absurd rfl hwa
        · exact absurd rfl hwb
        · exact Or.inl rfl
  have hd_eq_5 : ∀ w : Fin n, dFun w = ⟨5, by omega⟩ → w = b := by
    intro w hw
    by_cases hF : w ∈ Flower G q
    · rcases Finset.mem_biUnion.mp hF with ⟨j, _, hwj⟩
      by_cases hj0 : j = 0
      · subst hj0; rw [hd_0 w hwj] at hw; split_ifs at hw <;> (have hv := congrArg Fin.val hw; dsimp at hv; omega)
      · rw [hd_j j hj0 w hwj] at hw; have hv := congrArg Fin.val hw; dsimp at hv; have := j.isLt; omega
    · rw [hd_out w hF] at hw; split_ifs at hw with hwa hwb
      · have hv := congrArg Fin.val hw; dsimp at hv; omega
      · exact hwb
      · have hv := congrArg Fin.val hw; dsimp at hv; omega
  have hd_eq_123 : ∀ j : Fin 4, j ≠ 0 → ∀ w : Fin n, dFun w = ⟨j.val, by omega⟩ → w ∈ ExtPetal G q j := by
    intro j hj0 w hw
    have hjv : 1 ≤ j.val ∧ j.val ≤ 3 := by
      have : j.val ≠ 0 := fun h => hj0 (Fin.ext h); have := j.isLt; omega
    by_cases hF : w ∈ Flower G q
    · rcases Finset.mem_biUnion.mp hF with ⟨k, _, hwk⟩
      by_cases hk0 : k = 0
      · subst hk0; rw [hd_0 w hwk] at hw; split_ifs at hw <;> (have hv := congrArg Fin.val hw; dsimp at hv; omega)
      · rw [hd_j k hk0 w hwk] at hw; have hv := congrArg Fin.val hw; dsimp at hv
        have hkj : k = j := Fin.ext hv; exact hkj ▸ hwk
    · rw [hd_out w hF] at hw; split_ifs at hw <;> (have hv := congrArg Fin.val hw; dsimp at hv; omega)
  apply hnot6
  refine ⟨Coloring.mk dFun ?_⟩
  intro p r hpr heq
  have hval : (dFun p).val = (dFun r).val := congrArg Fin.val heq
  have hlt := (dFun p).isLt
  have hcases : (dFun p).val = 0 ∨ (dFun p).val = 1 ∨ (dFun p).val = 2 ∨
      (dFun p).val = 3 ∨ (dFun p).val = 4 ∨ (dFun p).val = 5 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4 | h5
  · rcases hd_eq_0 p (Fin.ext h0) with rfl | ⟨hp0, hnpc⟩ <;>
    rcases hd_eq_0 r (Fin.ext (hval.symm.trans h0)) with rfl | ⟨hr0, hnrc⟩
    · exact hpr.ne rfl
    · exact hnrc hpr.symm
    · exact hnpc hpr
    · exact extPetal_isIndep G hK5 q hq_clq 0 hp0 hr0 hpr
  · exact extPetal_isIndep G hK5 q hq_clq 1
      (hd_eq_123 1 (by decide) p (Fin.ext h1))
      (hd_eq_123 1 (by decide) r (Fin.ext (hval.symm.trans h1))) hpr
  · exact extPetal_isIndep G hK5 q hq_clq 2
      (hd_eq_123 2 (by decide) p (Fin.ext h2))
      (hd_eq_123 2 (by decide) r (Fin.ext (hval.symm.trans h2))) hpr
  · exact extPetal_isIndep G hK5 q hq_clq 3
      (hd_eq_123 3 (by decide) p (Fin.ext h3))
      (hd_eq_123 3 (by decide) r (Fin.ext (hval.symm.trans h3))) hpr
  · rcases hd_eq_4 p (Fin.ext h4) with rfl | ⟨hp0, hpc⟩ <;>
    rcases hd_eq_4 r (Fin.ext (hval.symm.trans h4)) with rfl | ⟨hr0, hrc⟩
    · exact hpr.ne rfl
    · exact hno_wa r hr0 hrc hpr.symm
    · exact hno_wa p hp0 hpc hpr
    · exact extPetal_isIndep G hK5 q hq_clq 0 hp0 hr0 hpr
  · have hp := hd_eq_5 p (Fin.ext h5)
    have hr := hd_eq_5 r (Fin.ext (hval.symm.trans h5))
    exact hpr.ne (hp.trans hr.symm)

/-- **Theorem 4 (`tihany_3_5_omega4_order_ge_20`)** (All `n ∈ ℕ`!):
**Every `7`-chromatic, `K_5`-free `(3, 5)`-Tihany counterexample containing a `K_4` has `n ≥ 20`!** -/
theorem tihany_3_5_omega4_order_ge_20 {n : ℕ} (G : SimpleGraph (Fin n))
    (hK5 : ∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) → K.card ≤ 4)
    (hnot6 : ¬ G.Colorable 6)
    (hno : ∀ S T : Finset (Fin n), Disjoint S T →
      G.IsClique (S : Set (Fin n)) → S.card = 3 →
      (G.induce (T : Set (Fin n))).Colorable 4)
    (q : Fin 4 → Fin n) (hq_clq : ∀ i j : Fin 4, i ≠ j → G.Adj (q i) (q j)) :
    20 ≤ n := by
  -- `|F(Q)| ≥ 16` (4 disjoint extended petals of size `≥ 4`).
  have hF_ge : 16 ≤ (Flower G q).card := by
    have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) (ExtPetal G q) :=
      fun _ _ _ _ hij => extPetal_disjoint G q hq_clq hij
    have hcard : (Flower G q).card = ∑ i : Fin 4, (ExtPetal G q i).card :=
      Finset.card_biUnion hpw
    have heach : ∀ i : Fin 4, 4 ≤ (ExtPetal G q i).card := fun i => by
      have hp := petal_card_ge_3 G hK5 hnot6 hno q hq_clq i
      have hnot : q i ∉ Petal G q i := by simp [Petal]
      unfold ExtPetal; rw [Finset.card_insert_of_notMem hnot]; omega
    calc 16 = ∑ _i : Fin 4, 4 := by simp
      _ ≤ ∑ i : Fin 4, (ExtPetal G q i).card := Finset.sum_le_sum (fun i _ => heach i)
      _ = (Flower G q).card := hcard.symm
  -- `G - F(Q)` is NOT `2`-colorable (otherwise `G` is `6`-colorable!).
  let R : Finset (Fin n) := Finset.univ \ Flower G q
  have hR_not2 : ¬ (G.induce (R : Set (Fin n))).Colorable 2 := by
    intro ⟨cR⟩; apply hnot6
    let dFun : Fin n → Fin 6 := fun w =>
      if hw0 : w ∈ ExtPetal G q 0 then ⟨0, by omega⟩
      else if hw1 : w ∈ ExtPetal G q 1 then ⟨1, by omega⟩
      else if hw2 : w ∈ ExtPetal G q 2 then ⟨2, by omega⟩
      else if hw3 : w ∈ ExtPetal G q 3 then ⟨3, by omega⟩
      else ⟨4 + (cR ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hF => by
          rcases Finset.mem_biUnion.mp hF with ⟨j, _, hwj⟩
          fin_cases j
          · exact hw0 hwj
          · exact hw1 hwj
          · exact hw2 hwj
          · exact hw3 hwj⟩⟩).val, by
            have hlt := (cR ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hF => by
              rcases Finset.mem_biUnion.mp hF with ⟨j, _, hwj⟩
              fin_cases j
              · exact hw0 hwj
              · exact hw1 hwj
              · exact hw2 hwj
              · exact hw3 hwj⟩⟩).isLt
            omega⟩
    refine ⟨Coloring.mk dFun ?_⟩
    intro a b hab
    have hval_ne : ∀ (u v : Fin 6), u.val ≠ v.val → u ≠ v := fun u v h heq => h (congrArg Fin.val heq)
    by_cases ha0 : a ∈ ExtPetal G q 0 <;> by_cases hb0 : b ∈ ExtPetal G q 0
    · exact (extPetal_isIndep G hK5 q hq_clq 0 ha0 hb0 hab).elim
    · have hda : dFun a = ⟨0, by omega⟩ := by dsimp only [dFun]; rw [dif_pos ha0]
      rw [hda]; dsimp only [dFun]; rw [dif_neg hb0]
      split_ifs <;> first
        | (exact hval_ne _ _ (by dsimp; omega))
        | (intro heq; have hv := congrArg Fin.val heq; change 0 = 4 + _ at hv; omega)
    · have hdb : dFun b = ⟨0, by omega⟩ := by dsimp only [dFun]; rw [dif_pos hb0]
      rw [hdb]; dsimp only [dFun]; rw [dif_neg ha0]
      split_ifs <;> first
        | (exact hval_ne _ _ (by dsimp; omega))
        | (intro heq; have hv := congrArg Fin.val heq; change 4 + _ = 0 at hv; omega)
    · by_cases ha1 : a ∈ ExtPetal G q 1 <;> by_cases hb1 : b ∈ ExtPetal G q 1
      · exact (extPetal_isIndep G hK5 q hq_clq 1 ha1 hb1 hab).elim
      · have hda : dFun a = ⟨1, by omega⟩ := by dsimp only [dFun]; rw [dif_neg ha0, dif_pos ha1]
        rw [hda]; dsimp only [dFun]; rw [dif_neg hb0, dif_neg hb1]
        split_ifs <;> first
          | (exact hval_ne _ _ (by dsimp; omega))
          | (intro heq; have hv := congrArg Fin.val heq; change 1 = 4 + _ at hv; omega)
      · have hdb : dFun b = ⟨1, by omega⟩ := by dsimp only [dFun]; rw [dif_neg hb0, dif_pos hb1]
        rw [hdb]; dsimp only [dFun]; rw [dif_neg ha0, dif_neg ha1]
        split_ifs <;> first
          | (exact hval_ne _ _ (by dsimp; omega))
          | (intro heq; have hv := congrArg Fin.val heq; change 4 + _ = 1 at hv; omega)
      · by_cases ha2 : a ∈ ExtPetal G q 2 <;> by_cases hb2 : b ∈ ExtPetal G q 2
        · exact (extPetal_isIndep G hK5 q hq_clq 2 ha2 hb2 hab).elim
        · have hda : dFun a = ⟨2, by omega⟩ := by dsimp only [dFun]; rw [dif_neg ha0, dif_neg ha1, dif_pos ha2]
          rw [hda]; dsimp only [dFun]; rw [dif_neg hb0, dif_neg hb1, dif_neg hb2]
          split_ifs <;> first
            | (exact hval_ne _ _ (by dsimp; omega))
            | (intro heq; have hv := congrArg Fin.val heq; change 2 = 4 + _ at hv; omega)
        · have hdb : dFun b = ⟨2, by omega⟩ := by dsimp only [dFun]; rw [dif_neg hb0, dif_neg hb1, dif_pos hb2]
          rw [hdb]; dsimp only [dFun]; rw [dif_neg ha0, dif_neg ha1, dif_neg ha2]
          split_ifs <;> first
            | (exact hval_ne _ _ (by dsimp; omega))
            | (intro heq; have hv := congrArg Fin.val heq; change 4 + _ = 2 at hv; omega)
        · by_cases ha3 : a ∈ ExtPetal G q 3 <;> by_cases hb3 : b ∈ ExtPetal G q 3
          · exact (extPetal_isIndep G hK5 q hq_clq 3 ha3 hb3 hab).elim
          · have hda : dFun a = ⟨3, by omega⟩ := by dsimp only [dFun]; rw [dif_neg ha0, dif_neg ha1, dif_neg ha2, dif_pos ha3]
            rw [hda]; dsimp only [dFun]; rw [dif_neg hb0, dif_neg hb1, dif_neg hb2, dif_neg hb3]
            intro heq; have hv := congrArg Fin.val heq; change 3 = 4 + _ at hv; omega
          · have hdb : dFun b = ⟨3, by omega⟩ := by dsimp only [dFun]; rw [dif_neg hb0, dif_neg hb1, dif_neg hb2, dif_pos hb3]
            rw [hdb]; dsimp only [dFun]; rw [dif_neg ha0, dif_neg ha1, dif_neg ha2, dif_neg ha3]
            intro heq; have hv := congrArg Fin.val heq; change 4 + _ = 3 at hv; omega
          · dsimp only [dFun]
            rw [dif_neg ha0, dif_neg ha1, dif_neg ha2, dif_neg ha3,
                dif_neg hb0, dif_neg hb1, dif_neg hb2, dif_neg hb3]
            have haR : a ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hF => by
              rcases Finset.mem_biUnion.mp hF with ⟨j, _, haj⟩
              fin_cases j
              · exact ha0 haj
              · exact ha1 haj
              · exact ha2 haj
              · exact ha3 haj⟩
            have hbR : b ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hF => by
              rcases Finset.mem_biUnion.mp hF with ⟨j, _, hbj⟩
              fin_cases j
              · exact hb0 hbj
              · exact hb1 hbj
              · exact hb2 hbj
              · exact hb3 hbj⟩
            intro heq; have hv := congrArg Fin.val heq; change 4 + _ = 4 + _ at hv
            exact cR.valid (show (G.induce (R : Set (Fin n))).Adj ⟨a, haR⟩ ⟨b, hbR⟩ from hab)
              (Fin.ext (Nat.add_left_cancel hv))
  -- Hence `|R| ≥ 3`. If `|R| = 3`, `G[R]` must be a triangle `K_3`, contradicting Theorem 3!
  have hR_ge3 : 3 ≤ R.card := by
    by_contra hlt
    apply hR_not2
    have hle2 : R.card ≤ 2 := by omega
    let e := Fintype.equivFin R
    refine ⟨Coloring.mk (fun w => ⟨(e w).val, by
      have h1 : (e w).val < Fintype.card R := (e w).isLt
      have h2 : Fintype.card R = R.card := Fintype.card_coe R
      omega⟩) ?_⟩
    intro p r hpr heq
    have hv : (e p).val = (e r).val := by
      have := congrArg Fin.val heq; dsimp only at this; exact this
    exact hpr.ne (e.injective (Fin.ext hv))
  have hR_ne3 : R.card ≠ 3 := by
    intro hR3
    obtain ⟨x, y, z, hxy_ne, hxz_ne, hyz_ne, hReq⟩ := Finset.card_eq_three.mp hR3
    have hmem_R : ∀ w : Fin n, w ∉ Flower G q → w = x ∨ w = y ∨ w = z := fun w hw => by
      have : w ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw⟩
      rw [hReq] at this; simpa using this
    have hC_out : x ∉ Flower G q ∧ y ∉ Flower G q ∧ z ∉ Flower G q := by
      have hx : x ∈ R := by rw [hReq]; simp
      have hy : y ∈ R := by rw [hReq]; simp
      have hz : z ∈ R := by rw [hReq]; simp
      exact ⟨(Finset.mem_sdiff.mp hx).2, (Finset.mem_sdiff.mp hy).2, (Finset.mem_sdiff.mp hz).2⟩
    have hall_adj : G.Adj x y ∧ G.Adj x z ∧ G.Adj y z := by
      by_contra hnot_clq
      -- If any pair is non-adjacent, `G[R]` is `2`-colorable!
      apply hR_not2
      have hcol2 : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
          (∀ w : Fin n, w ∈ R → w = a ∨ w = b ∨ w = c) → ¬ G.Adj a b →
          (G.induce (R : Set (Fin n))).Colorable 2 := by
        intro a b c hab hac hbc hcovR hnab
        refine ⟨Coloring.mk (fun w => if w.1 = c then ⟨1, by omega⟩ else ⟨0, by omega⟩) ?_⟩
        intro p r hpr
        rcases hcovR p.1 p.2 with hp | hp | hp <;> rcases hcovR r.1 r.2 with hr | hr | hr
        · exact absurd (hp.trans hr.symm) (fun h => hpr.ne (Subtype.ext h))
        · exact absurd (hp ▸ hr ▸ hpr) hnab
        · simp [hp, hr, hac]
        · exact absurd (hr ▸ hp ▸ hpr.symm) hnab
        · exact absurd (hp.trans hr.symm) (fun h => hpr.ne (Subtype.ext h))
        · simp [hp, hr, hbc]
        · simp [hp, hr, hac]
        · simp [hp, hr, hbc]
        · exact absurd (hp.trans hr.symm) (fun h => hpr.ne (Subtype.ext h))
      by_cases h1 : G.Adj x y
      · by_cases h2 : G.Adj x z
        · have h3 : ¬ G.Adj y z := fun h => hnot_clq ⟨h1, h2, h⟩
          exact hcol2 y z x hyz_ne hxy_ne.symm hxz_ne.symm
            (fun w hw => by rw [hReq] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                            rcases hw with rfl | rfl | rfl <;> simp) h3
        · exact hcol2 x z y hxz_ne hxy_ne hyz_ne.symm
            (fun w hw => by rw [hReq] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                            rcases hw with rfl | rfl | rfl <;> simp) h2
      · exact hcol2 x y z hxy_ne hxz_ne hyz_ne
          (fun w hw => by rw [hReq] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                          rcases hw with rfl | rfl | rfl <;> simp) h1
    exact tihany_3_5_omega4_outside_not_K3 G hK5 hnot6 hno q hq_clq
      hall_adj.1 hall_adj.2.1 hall_adj.2.2 hmem_R hC_out
  have hpart : (Flower G q).card + R.card = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Flower G q))
    rw [Finset.card_univ, Fintype.card_fin] at this
    change R.card + (Flower G q).card = n at this
    omega
  omega

end Erdos628Tihany35Omega4K3
