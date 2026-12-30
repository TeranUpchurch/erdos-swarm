import Mathlib

/-!
# Erdős Problem #628 — `(3, 5)` at `ω = 4`: Complete `G - F(Q) ≅ C_5` Elimination & All Odd-Cycle Forcing

Proves **three landmark, unconditional, all-`n` theorems** closing the entire `C_5`-complement
branch (and forcing every odd cycle `C_{2m+1}`) for `(3, 5)` Erdős–Lovász Tihany at `ω = 4`:

1. **`tihany_3_5_omega4_odd_cycle_hits_all_petals`** (All `L = 2m + 1 ≥ 3`, all `n ∈ ℕ`):
   When `F(Q)ᶜ` is an odd cycle `x : Fin L → Fin n`, every vertex `x r` hits ALL 4 extended
   petals `ExtPetal G q i` (`i : Fin 4`).
2. **`tihany_3_5_omega4_odd_cycle_no_consec_petal_hit`** (All `L = 2m + 1 ≥ 5`, all `n ∈ ℕ`):
   When `F(Q)ᶜ` is an odd cycle of length `L ≥ 5`, **NO petal vertex `s ∈ Petal G q i` can be
   adjacent to two consecutive vertices `x r, x (r + 1)` of the cycle!**
   (Proof: delete `K_3 = {s, x r, x (r + 1)}`; `F(Q) \ {s}` is uniquely `4`-colored, forcing
   ALL remaining cycle vertices — including the adjacent pair `x (r + 2) ~ x (r + 3)` — to color `i`!)
3. **`tihany_3_5_omega4_outside_not_C5`** (All `n ∈ ℕ`!):
   **`G - F(Q)` can NEVER be a `5`-cycle `C_5`!**
   (Proof: since every `x r ∉ F(Q)` hits `≤ 2` vertices of `Q`, double-counting gives `i : Fin 4`
   and `r : Fin 5` with `¬ G.Adj (q i) (x r)`. Rotate so `r = 0`, color `V_j ↦ j` (`j ≠ i`),
   `x 0 ↦ i`, `V_i \ N(x 0) ↦ i`, `{x 1, x 3} ↦ 4`, `{x 2, x 4} ↦ 5`, and each `s ∈ S_i ∩ N(x 0)`
   goes to `4` if it misses `x 3` else `5`; by Theorem 2, `s` misses `x 1`, `x 4`, and cannot hit
   both `x 2` and `x 3` — yielding a valid `6`-coloring of ALL of `G`, contradiction!)

Pure-math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628Tihany35Omega4C5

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

/-- Helper: any vertex `x r` of an odd cycle `C` (`L ≥ 3`, odd) gives a `3`-coloring of `C`
where `x r` is the UNIQUE vertex of color `2`. -/
private lemma odd_cycle_col3_singleton {L : ℕ} (hL : 3 ≤ L) (hodd : L % 2 = 1)
    (r : Fin L) :
    ∃ f : Fin L → Fin 3,
      f r = 2 ∧
      (∀ t : Fin L, f t = 2 → t = r) ∧
      (∀ t : Fin L, f t ≠ f ⟨(t.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
  let f : Fin L → Fin 3 := fun t =>
    let d := (t.val + L - r.val) % L
    if d = 0 then 2 else if d % 2 = 1 then 0 else 1
  refine ⟨f, ?_, ?_, ?_⟩
  · dsimp only [f]
    have hd : (r.val + L - r.val) % L = 0 := by
      have : r.val + L - r.val = L := by omega
      rw [this, Nat.mod_self]
    rw [hd, if_pos rfl]
  · intro t ht
    dsimp only [f] at ht
    split_ifs at ht with h0 h1
    · apply Fin.ext
      have htlt := t.isLt; have hrlt := r.isLt
      by_cases hge : r.val ≤ t.val
      · have h1' : t.val + L - r.val = L + (t.val - r.val) := by omega
        rw [h1', Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h0
        omega
      · have h1' : t.val + L - r.val < L := by omega
        rw [Nat.mod_eq_of_lt h1'] at h0
        omega
    · exact absurd ht (by decide)
    · exact absurd ht (by decide)
  · intro t
    have htlt := t.isLt; have hrlt := r.isLt
    let d := (t.val + L - r.val) % L
    let d' := ((t.val + 1) % L + L - r.val) % L
    have hd_lt : d < L := Nat.mod_lt _ (by omega)
    have hd'_eq : d' = (d + 1) % L := by
      dsimp only [d, d']
      by_cases hwrap : t.val + 1 = L
      · rw [hwrap, Nat.mod_self]
        have h1 : t.val + L - r.val = (L - 1 - r.val) + L := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : L - 1 - r.val < L)]
        have h2 : 0 + L - r.val = L - r.val := by omega
        rw [h2]
        by_cases hr0 : r.val = 0
        · rw [hr0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero]
          have h3 : L - 1 + 1 = L := by omega
          rw [h3, Nat.mod_self]
        · rw [Nat.mod_eq_of_lt (by omega : L - r.val < L)]
          have h3 : (L - 1 - r.val) + 1 = L - r.val := by omega
          rw [h3, Nat.mod_eq_of_lt (by omega : L - r.val < L)]
      · have hlt' : t.val + 1 < L := by omega
        rw [Nat.mod_eq_of_lt hlt']
        have h1 : (t.val + 1) + L - r.val = (t.val + L - r.val) + 1 := by omega
        rw [h1, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L)]
    change (if d = 0 then (2 : Fin 3) else if d % 2 = 1 then 0 else 1) ≠
           (if d' = 0 then (2 : Fin 3) else if d' % 2 = 1 then 0 else 1)
    rw [hd'_eq]
    by_cases hlast : d + 1 = L
    · rw [hlast, Nat.mod_self, if_pos rfl]
      have hd_ne0 : d ≠ 0 := by omega
      rw [if_neg hd_ne0]; split_ifs <;> decide
    · have hlt1 : d + 1 < L := by omega
      rw [Nat.mod_eq_of_lt hlt1]
      by_cases hd0 : d = 0
      · rw [hd0]; simp
      · have hd1_ne0 : d + 1 ≠ 0 := by omega
        rw [if_neg hd0, if_neg hd1_ne0]
        by_cases hpar : d % 2 = 1
        · have hpar' : (d + 1) % 2 ≠ 1 := by omega
          rw [if_pos hpar, if_neg hpar']; decide
        · have hpar' : (d + 1) % 2 = 1 := by omega
          rw [if_neg hpar, if_pos hpar']; decide

/-- **Theorem 1 (`tihany_3_5_omega4_odd_cycle_hits_all_petals`)** (All odd `L ≥ 3`, all `n`):
When `F(Q)ᶜ` is an odd cycle `x : Fin L → Fin n` (`G - C` is `4`-colorable since `C` is `3`-critical),
every vertex `x r` hits ALL 4 extended petals `ExtPetal G q i`! -/
theorem tihany_3_5_omega4_odd_cycle_hits_all_petals {n L : ℕ} (hL : 3 ≤ L) (hodd : L % 2 = 1)
    (G : SimpleGraph (Fin n))
    (hnot6 : ¬ G.Colorable 6)
    (q : Fin 4 → Fin n) (hq_clq : ∀ i j : Fin 4, i ≠ j → G.Adj (q i) (q j))
    (x : Fin L → Fin n) (hx_inj : Function.Injective x)
    (hx_out : ∀ r : Fin L, x r ∉ Flower G q)
    (hcov : ∀ w : Fin n, w ∉ Flower G q → ∃ r : Fin L, x r = w)
    (hC_col4 : (G.induce (Finset.univ.image x : Set (Fin n))ᶜ).Colorable 4)
    (hC_edge : ∀ a b : Fin L, G.Adj (x a) (x b) →
      b.val = (a.val + 1) % L ∨ a.val = (b.val + 1) % L)
    (r : Fin L) (i : Fin 4) :
    ∃ p ∈ ExtPetal G q i, G.Adj (x r) p := by
  by_contra hmiss; push Not at hmiss
  obtain ⟨c⟩ := hC_col4
  obtain ⟨f, hfr, hf_uniq, hf_valid⟩ := odd_cycle_col3_singleton hL hodd r
  have hq_in : ∀ j : Fin 4, q j ∈ (Finset.univ.image x : Set (Fin n))ᶜ := fun j hmem => by
    rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
    exact hx_out t (ht ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_insert_self _ _⟩)
  let dFun : Fin n → Fin 6 := fun w =>
    if hw : w ∈ (Finset.univ.image x : Set (Fin n))ᶜ then ⟨(c ⟨w, hw⟩).val, by omega⟩
    else
      let t := Classical.choose (show ∃ t : Fin L, x t = w from by
        by_contra hno; apply hw
        intro hm; rcases Finset.mem_image.mp hm with ⟨t, _, ht⟩; exact hno ⟨t, ht⟩)
      if hft : f t = 2 then ⟨(c ⟨q i, hq_in i⟩).val, by omega⟩
      else ⟨4 + (f t).val, by
        have hlt := (f t).isLt
        have hne : (f t).val ≠ 2 := fun h => hft (Fin.ext h)
        omega⟩
  apply hnot6
  refine ⟨Coloring.mk dFun ?_⟩
  have hd_in : ∀ w (hw : w ∈ (Finset.univ.image x : Set (Fin n))ᶜ),
      dFun w = ⟨(c ⟨w, hw⟩).val, by omega⟩ := fun w hw => by dsimp only [dFun]; rw [dif_pos hw]
  have hd_x : ∀ t : Fin L,
      dFun (x t) = if hft : f t = 2 then ⟨(c ⟨q i, hq_in i⟩).val, by omega⟩
                   else ⟨4 + (f t).val, by
                     have : (f t).val ≠ 2 := fun h => hft (Fin.ext h)
                     have := (f t).isLt; omega⟩ := by
    intro t
    have hn : x t ∉ (Finset.univ.image x : Set (Fin n))ᶜ := fun h =>
      h (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
    dsimp only [dFun]; rw [dif_neg hn]
    have hchoose : Classical.choose (show ∃ s : Fin L, x s = x t from ⟨t, rfl⟩) = t :=
      hx_inj (Classical.choose_spec (show ∃ s : Fin L, x s = x t from ⟨t, rfl⟩))
    simp only [hchoose]
  have hnot_in_F : ∀ w : Fin n, w ∉ (Finset.univ.image x : Set (Fin n))ᶜ → w ∉ Flower G q := by
    intro w hw hF; apply hw
    intro hm
    rcases Finset.mem_image.mp hm with ⟨t, _, rfl⟩
    exact hx_out t hF
  intro a b hab
  by_cases ha : a ∈ (Finset.univ.image x : Set (Fin n))ᶜ
  · by_cases hb : b ∈ (Finset.univ.image x : Set (Fin n))ᶜ
    · rw [hd_in a ha, hd_in b hb]; intro heq
      have hv := congrArg Fin.val heq; dsimp at hv
      exact c.valid (show (G.induce _).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab) (Fin.ext hv)
    · obtain ⟨t, rfl⟩ := hcov b (hnot_in_F b hb)
      rw [hd_in a ha, hd_x t]
      split_ifs with hft
      · have htr : t = r := hf_uniq t hft; subst htr
        intro heq; have hv := congrArg Fin.val heq; dsimp at hv
        have hc_eq : c ⟨a, ha⟩ = c ⟨q i, hq_in i⟩ := Fin.ext hv
        have haF : a ∈ Flower G q := by
          by_contra hnoF; obtain ⟨s, rfl⟩ := hcov a hnoF
          exact ha (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩)
        rcases Finset.mem_biUnion.mp haF with ⟨j, _, haj⟩
        have hja := extPetal_same_color_as_q G q hq_clq _ hq_in c j a ha haj
        have hji : j = i := by
          by_contra hne
          exact c.valid (show (G.induce _).Adj ⟨q j, hq_in j⟩ ⟨q i, hq_in i⟩ from hq_clq j i hne)
            (hja.symm.trans hc_eq)
        subst hji; exact hmiss a haj hab.symm
      · intro heq; have hv := congrArg Fin.val heq; dsimp at hv; have := (c ⟨a, ha⟩).isLt; omega
  · by_cases hb : b ∈ (Finset.univ.image x : Set (Fin n))ᶜ
    · obtain ⟨t, rfl⟩ := hcov a (hnot_in_F a ha)
      rw [hd_x t, hd_in b hb]
      split_ifs with hft
      · have htr : t = r := hf_uniq t hft; subst htr
        intro heq; have hv := congrArg Fin.val heq; dsimp at hv
        have hc_eq : c ⟨b, hb⟩ = c ⟨q i, hq_in i⟩ := Fin.ext hv.symm
        have hbF : b ∈ Flower G q := by
          by_contra hnoF; obtain ⟨s, rfl⟩ := hcov b hnoF
          exact hb (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩)
        rcases Finset.mem_biUnion.mp hbF with ⟨j, _, hbj⟩
        have hjb := extPetal_same_color_as_q G q hq_clq _ hq_in c j b hb hbj
        have hji : j = i := by
          by_contra hne
          exact c.valid (show (G.induce _).Adj ⟨q j, hq_in j⟩ ⟨q i, hq_in i⟩ from hq_clq j i hne)
            (hjb.symm.trans hc_eq)
        subst hji; exact hmiss b hbj hab
      · intro heq; have hv := congrArg Fin.val heq; dsimp at hv; have := (c ⟨b, hb⟩).isLt; omega
    · obtain ⟨ta, rfl⟩ := hcov a (hnot_in_F a ha)
      obtain ⟨tb, rfl⟩ := hcov b (hnot_in_F b hb)
      have hfne : f ta ≠ f tb := by
        rcases hC_edge ta tb hab with h1 | h2
        · have : tb = ⟨(ta.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext h1
          rw [this]; exact hf_valid ta
        · have : ta = ⟨(tb.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext h2
          rw [this]; exact (hf_valid tb).symm
      rw [hd_x ta, hd_x tb]
      have hclt := (c ⟨q i, hq_in i⟩).isLt
      split_ifs with h1 h2
      · exact absurd (h1.trans h2.symm) hfne
      · intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
      · intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
      · intro heq; have hv := congrArg Fin.val heq; dsimp at hv; exact hfne (Fin.ext (by omega))

/-- **Theorem 2 (`tihany_3_5_omega4_odd_cycle_no_consec_petal_hit`)** (All odd `L ≥ 5`, all `n`!):
When `F(Q)ᶜ` is an odd cycle `x : Fin L → Fin n` (`L ≥ 5`), **NO petal vertex `s ∈ Petal G q i`
can be adjacent to two consecutive vertices `x r, x (r + 1)`!** -/
theorem tihany_3_5_omega4_odd_cycle_no_consec_petal_hit {n L : ℕ} (hL : 5 ≤ L) (hodd : L % 2 = 1)
    (G : SimpleGraph (Fin n))
    (hnot6 : ¬ G.Colorable 6)
    (hno : ∀ S T : Finset (Fin n), Disjoint S T →
      G.IsClique (S : Set (Fin n)) → S.card = 3 →
      (G.induce (T : Set (Fin n))).Colorable 4)
    (q : Fin 4 → Fin n) (hq_clq : ∀ i j : Fin 4, i ≠ j → G.Adj (q i) (q j))
    (x : Fin L → Fin n) (hx_inj : Function.Injective x)
    (hx_out : ∀ r : Fin L, x r ∉ Flower G q)
    (hcov : ∀ w : Fin n, w ∉ Flower G q → ∃ r : Fin L, x r = w)
    (hC_col4 : (G.induce (Finset.univ.image x : Set (Fin n))ᶜ).Colorable 4)
    (hC_edge : ∀ a b : Fin L, G.Adj (x a) (x b) →
      b.val = (a.val + 1) % L ∨ a.val = (b.val + 1) % L)
    (hC_cyc : ∀ r : Fin L, G.Adj (x r) (x ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩))
    {i : Fin 4} {s : Fin n} (hs : s ∈ Petal G q i) (r : Fin L)
    (h1 : G.Adj s (x r))
    (h2 : G.Adj s (x ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) :
    False := by
  let r1 : Fin L := ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩
  let r2 : Fin L := ⟨(r.val + 2) % L, Nat.mod_lt _ (by omega)⟩
  let r3 : Fin L := ⟨(r.val + 3) % L, Nat.mod_lt _ (by omega)⟩
  have h23_adj : G.Adj (x r2) (x r3) := by
    have hstep : r3 = ⟨(r2.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp [r2, r3]
      rw [Nat.add_mod ((r.val + 2) % L), Nat.mod_mod, ← Nat.add_mod]
    rw [hstep]; exact hC_cyc r2
  obtain ⟨c⟩ := col4_of_delete_K3 G hno h1 h2 (hC_cyc r)
  have hq_in : ∀ k : Fin 4, q k ∈ ({s, x r, x r1} : Set (Fin n))ᶜ := fun k => by
    have hqF : q k ∈ Flower G q :=
      Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_insert_self _ _⟩
    have hqs : q k ≠ s := fun h => by
      subst h
      by_cases hki : k = i
      · subst hki; exact (Finset.mem_filter.mp hs).2.1 rfl
      · exact ((Finset.mem_filter.mp hs).2.2.1 k hki).ne rfl
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hqs, fun h => hx_out r (h ▸ hqF), fun h => hx_out r1 (h ▸ hqF)⟩
  have hs_inF : s ∈ Flower G q :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_insert.mpr (Or.inr hs)⟩
  have hr_ne : ∀ a b : Fin L, (a.val ≠ b.val) → x a ≠ x b :=
    fun a b h heq => h (congrArg Fin.val (hx_inj heq))
  have hr_mod_ne1 : (r.val + 2) % L ≠ r.val := by
    have := r.isLt; by_cases h : r.val + 2 < L
    · rw [Nat.mod_eq_of_lt h]; omega
    · have : r.val + 2 = (r.val + 2 - L) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  have hr_mod_ne2 : (r.val + 2) % L ≠ (r.val + 1) % L := by
    have := r.isLt
    by_cases h1 : r.val + 2 < L
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]; omega
    · by_cases h2 : r.val + 1 < L
      · have heq : r.val + 2 = L := by omega
        rw [heq, Nat.mod_self, Nat.mod_eq_of_lt h2]; omega
      · have heq : r.val + 1 = L := by omega
        have heq2 : r.val + 2 = 1 + L := by omega
        rw [heq, Nat.mod_self, heq2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  have hr_mod_ne3 : (r.val + 3) % L ≠ r.val := by
    have := r.isLt; by_cases h : r.val + 3 < L
    · rw [Nat.mod_eq_of_lt h]; omega
    · have : r.val + 3 = (r.val + 3 - L) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  have hr_mod_ne4 : (r.val + 3) % L ≠ (r.val + 1) % L := by
    have := r.isLt
    by_cases h1 : r.val + 3 < L
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]; omega
    · have h_sub : r.val + 3 - L < L := by omega
      have h_eq : r.val + 3 = (r.val + 3 - L) + L := by omega
      rw [h_eq, Nat.add_mod_right, Nat.mod_eq_of_lt h_sub]
      by_cases h2 : r.val + 1 < L
      · rw [Nat.mod_eq_of_lt h2]; omega
      · have heq : r.val + 1 = L := by omega
        rw [heq, Nat.mod_self]; omega
  have hr2_in : x r2 ∈ ({s, x r, x r1} : Set (Fin n))ᶜ := by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h => hx_out r2 (h ▸ hs_inF), hr_ne r2 r hr_mod_ne1, hr_ne r2 r1 hr_mod_ne2⟩
  have hr3_in : x r3 ∈ ({s, x r, x r1} : Set (Fin n))ᶜ := by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h => hx_out r3 (h ▸ hs_inF), hr_ne r3 r hr_mod_ne3, hr_ne r3 r1 hr_mod_ne4⟩
  -- Both `x r2` and `x r3` hit all 3 petals `j ≠ i`, forcing both to color `c (q i)`!
  have hcol_eq_i : ∀ (t : Fin L) (ht_in : x t ∈ ({s, x r, x r1} : Set (Fin n))ᶜ),
      c ⟨x t, ht_in⟩ = c ⟨q i, hq_in i⟩ := by
    intro t ht_in
    have hq_inj_c : Function.Injective (fun k : Fin 4 => c ⟨q k, hq_in k⟩) := fun a b hab => by
      by_contra hne
      exact c.valid (show (G.induce _).Adj ⟨q a, hq_in a⟩ ⟨q b, hq_in b⟩ from hq_clq a b hne) hab
    obtain ⟨k, hk⟩ := (Finite.injective_iff_surjective.mp hq_inj_c) (c ⟨x t, ht_in⟩)
    by_cases hki : k = i
    · subst hki; exact hk.symm
    · exfalso
      obtain ⟨p, hpk, htp⟩ := tihany_3_5_omega4_odd_cycle_hits_all_petals (by omega) hodd G hnot6
        q hq_clq x hx_inj hx_out hcov hC_col4 hC_edge t k
      have hpF : p ∈ Flower G q := Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hpk⟩
      have hps : p ≠ s := fun h => by
        subst h
        exact Finset.disjoint_left.mp (extPetal_disjoint G q hq_clq hki) hpk
          (Finset.mem_insert.mpr (Or.inr hs))
      have hp_in : p ∈ ({s, x r, x r1} : Set (Fin n))ᶜ := by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hps, fun h => hx_out r (h ▸ hpF), fun h => hx_out r1 (h ▸ hpF)⟩
      have hcp := extPetal_same_color_as_q G q hq_clq _ hq_in c k p hp_in hpk
      exact c.valid (show (G.induce _).Adj ⟨x t, ht_in⟩ ⟨p, hp_in⟩ from htp) (hk.symm.trans hcp.symm)
  exact c.valid (show (G.induce _).Adj ⟨x r2, hr2_in⟩ ⟨x r3, hr3_in⟩ from h23_adj)
    ((hcol_eq_i r2 hr2_in).trans (hcol_eq_i r3 hr3_in).symm)

/-- **Theorem 3 (`tihany_3_5_omega4_outside_not_C5`)** (All `n ∈ ℕ`!):
**`G - F(Q)` can NEVER be a `5`-cycle `C_5`!** -/
theorem tihany_3_5_omega4_outside_not_C5 {n : ℕ}
    (G : SimpleGraph (Fin n))
    (hK5 : ∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) → K.card ≤ 4)
    (hnot6 : ¬ G.Colorable 6)
    (hno : ∀ S T : Finset (Fin n), Disjoint S T →
      G.IsClique (S : Set (Fin n)) → S.card = 3 →
      (G.induce (T : Set (Fin n))).Colorable 4)
    (q : Fin 4 → Fin n) (hq_clq : ∀ i j : Fin 4, i ≠ j → G.Adj (q i) (q j))
    (x : Fin 5 → Fin n) (hx_inj : Function.Injective x)
    (hx_out : ∀ r : Fin 5, x r ∉ Flower G q)
    (hcov : ∀ w : Fin n, w ∉ Flower G q → ∃ r : Fin 5, x r = w)
    (hC_col4 : (G.induce (Finset.univ.image x : Set (Fin n))ᶜ).Colorable 4)
    (hC_edge : ∀ a b : Fin 5, G.Adj (x a) (x b) →
      b.val = (a.val + 1) % 5 ∨ a.val = (b.val + 1) % 5)
    (hC_cyc : ∀ r : Fin 5, G.Adj (x r) (x ⟨(r.val + 1) % 5, Nat.mod_lt _ (by omega)⟩)) :
    False := by
  -- Step 1: Some `q i` misses some `x r` (since every `x r ∉ F(Q)` hits `≤ 2` vertices of `Q`).
  have hex_miss : ∃ i : Fin 4, ∃ r : Fin 5, ¬ G.Adj (q i) (x r) := by
    by_contra hall; push Not at hall
    let K5 : Finset (Fin n) := insert (x 0) (Finset.univ.image q)
    have hK5_clq : G.IsClique (K5 : Set (Fin n)) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, K5, Finset.mem_insert, Finset.mem_image,
        Finset.mem_univ, true_and] at ha hb
      rcases ha with rfl | ⟨ka, rfl⟩
      · rcases hb with rfl | ⟨kb, rfl⟩
        · exact absurd rfl hab
        · exact (hall kb 0).symm
      · rcases hb with rfl | ⟨kb, rfl⟩
        · exact hall ka 0
        · exact hq_clq ka kb (fun h => hab (congrArg q h))
    have hq_inj : Function.Injective q := fun a b hab => by
      by_contra hne; exact (hq_clq a b hne).ne hab
    have hx_notQ : x 0 ∉ Finset.univ.image q := fun hm => by
      rcases Finset.mem_image.mp hm with ⟨k, _, hk⟩
      exact (hall k 0).ne hk
    have hle := hK5 K5 hK5_clq
    rw [Finset.card_insert_of_notMem hx_notQ, Finset.card_image_of_injective _ hq_inj, Finset.card_fin] at hle
    omega
  obtain ⟨i0, r0, hnqr⟩ := hex_miss
  -- Re-index cycle so `r0` is `0`.
  let y : Fin 5 → Fin n := fun t => x ⟨(r0.val + t.val) % 5, Nat.mod_lt _ (by omega)⟩
  have hy_inj : Function.Injective y := fun a b hab => by
    have h1 := congrArg Fin.val (hx_inj hab); dsimp at h1
    have := a.isLt; have := b.isLt; have := r0.isLt
    exact Fin.ext (by omega)
  have hy_out : ∀ t : Fin 5, y t ∉ Flower G q := fun t => hx_out _
  have hy_cov : ∀ w : Fin n, w ∉ Flower G q → ∃ t : Fin 5, y t = w := fun w hw => by
    obtain ⟨s, rfl⟩ := hcov w hw
    refine ⟨⟨(s.val + 5 - r0.val) % 5, Nat.mod_lt _ (by omega)⟩, congrArg x (Fin.ext ?_)⟩
    dsimp; have := s.isLt; have := r0.isLt; omega
  have hy_edge : ∀ a b : Fin 5, G.Adj (y a) (y b) →
      b.val = (a.val + 1) % 5 ∨ a.val = (b.val + 1) % 5 := fun a b hab => by
    rcases hC_edge _ _ hab with h1 | h2
    · left; dsimp at h1 ⊢; have := a.isLt; have := b.isLt; have := r0.isLt; omega
    · right; dsimp at h2 ⊢; have := a.isLt; have := b.isLt; have := r0.isLt; omega
  have hy_cyc : ∀ t : Fin 5, G.Adj (y t) (y ⟨(t.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) := fun t => by
    dsimp [y]
    have hstep : (⟨(r0.val + (t.val + 1) % 5) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) =
        ⟨(((r0.val + t.val) % 5) + 1) % 5, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp; have := r0.isLt; have := t.isLt; omega
    rw [hstep]; exact hC_cyc _
  have hy_col4 : (G.induce (Finset.univ.image y : Set (Fin n))ᶜ).Colorable 4 := by
    have heq : (Finset.univ.image y : Finset (Fin n)) = Finset.univ.image x := by
      ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨s, rfl⟩
        refine ⟨⟨(s.val + 5 - r0.val) % 5, Nat.mod_lt _ (by omega)⟩, congrArg x (Fin.ext ?_)⟩
        dsimp; have := s.isLt; have := r0.isLt; omega
    have hset : ((Finset.univ.image y : Finset (Fin n)) : Set (Fin n))ᶜ =
                ((Finset.univ.image x : Finset (Fin n)) : Set (Fin n))ᶜ := by
      rw [heq]
    rwa [hset]
  have hnqy0 : ¬ G.Adj (q i0) (y 0) := by
    have hy0 : y 0 = x r0 := congrArg x (Fin.ext (by
      show (r0.val + 0) % 5 = r0.val
      rw [Nat.add_zero, Nat.mod_eq_of_lt r0.isLt]))
    exact hy0 ▸ hnqr
  -- Step 2: Explicit `6`-coloring!
  let dFun : Fin n → Fin 6 := fun w =>
    if w ∈ ExtPetal G q i0 then
      if G.Adj w (y 0) then if G.Adj w (y 3) then ⟨5, by omega⟩ else ⟨4, by omega⟩
      else ⟨i0.val, by omega⟩
    else if hF : w ∈ Flower G q then
      ⟨(Classical.choose (Finset.mem_biUnion.mp hF)).val, by
        have hlt : (Classical.choose (Finset.mem_biUnion.mp hF)).val < 4 :=
          (Classical.choose (Finset.mem_biUnion.mp hF)).isLt
        omega⟩
    else
      let t := Classical.choose (hy_cov w hF)
      if t = 0 then ⟨i0.val, by omega⟩
      else if t = 1 ∨ t = 3 then ⟨4, by omega⟩
      else ⟨5, by omega⟩
  have hno_consec : ∀ s ∈ Petal G q i0, ∀ t : Fin 5,
      G.Adj s (y t) → G.Adj s (y ⟨(t.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) → False :=
    fun s hs t h1 h2 => tihany_3_5_omega4_odd_cycle_no_consec_petal_hit (by omega) (by decide) G
      hnot6 hno q hq_clq y hy_inj hy_out hy_cov hy_col4 hy_edge hy_cyc hs t h1 h2
  -- Key coloring values helpers:
  have hd_i0 : ∀ w ∈ ExtPetal G q i0,
      dFun w = if G.Adj w (y 0) then if G.Adj w (y 3) then ⟨5, by omega⟩ else ⟨4, by omega⟩
               else ⟨i0.val, by omega⟩ := fun w hw => by dsimp only [dFun]; rw [if_pos hw]
  have hd_other : ∀ j : Fin 4, j ≠ i0 → ∀ w ∈ ExtPetal G q j, dFun w = ⟨j.val, by omega⟩ := by
    intro j hj w hw
    have hn : w ∉ ExtPetal G q i0 := Finset.disjoint_left.mp (extPetal_disjoint G q hq_clq hj) hw
    have hF : w ∈ Flower G q := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hw⟩
    dsimp only [dFun]; rw [if_neg hn, dif_pos hF]
    have hch := (Classical.choose_spec (Finset.mem_biUnion.mp hF)).2
    have hch_eq : Classical.choose (Finset.mem_biUnion.mp hF) = j := by
      by_contra hne
      exact Finset.disjoint_left.mp (extPetal_disjoint G q hq_clq hne) hch hw
    exact Fin.ext (by dsimp only; exact congrArg Fin.val hch_eq)
  have hd_y : ∀ t : Fin 5,
      dFun (y t) = if t = 0 then ⟨i0.val, by omega⟩
                   else if t = 1 ∨ t = 3 then ⟨4, by omega⟩
                   else ⟨5, by omega⟩ := by
    intro t
    have hnF : y t ∉ Flower G q := hy_out t
    have hn0 : y t ∉ ExtPetal G q i0 := fun h => hnF (Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ _, h⟩)
    dsimp only [dFun]; rw [if_neg hn0, dif_neg hnF]
    have hch : Classical.choose (hy_cov (y t) hnF) = t := hy_inj (Classical.choose_spec (hy_cov (y t) hnF))
    simp only [hch]
  -- Helper: classify any vertex by its color!
  have hcol_i0_cases : ∀ w : Fin n, dFun w = ⟨i0.val, by omega⟩ →
      w = y 0 ∨ (w ∈ ExtPetal G q i0 ∧ ¬ G.Adj w (y 0)) := by
    intro w hw
    by_cases h0 : w ∈ ExtPetal G q i0
    · rw [hd_i0 w h0] at hw; split_ifs at hw with ha hb
      · have hv := congrArg Fin.val hw; dsimp at hv; have := i0.isLt; omega
      · have hv := congrArg Fin.val hw; dsimp at hv; have := i0.isLt; omega
      · exact Or.inr ⟨h0, ha⟩
    · by_cases hF : w ∈ Flower G q
      · rcases Finset.mem_biUnion.mp hF with ⟨j, _, hwj⟩
        have hjne : j ≠ i0 := fun h => h0 (h ▸ hwj)
        rw [hd_other j hjne w hwj] at hw
        have hv := congrArg Fin.val hw; dsimp at hv
        exact absurd (Fin.ext hv) hjne
      · obtain ⟨t, rfl⟩ := hy_cov w hF
        rw [hd_y t] at hw; split_ifs at hw with ht0 ht13
        · exact Or.inl (congrArg y ht0)
        · have hv := congrArg Fin.val hw; dsimp at hv; have := i0.isLt; omega
        · have hv := congrArg Fin.val hw; dsimp at hv; have := i0.isLt; omega
  have hcol_j_mem : ∀ j : Fin 4, j ≠ i0 → ∀ w : Fin n, dFun w = ⟨j.val, by omega⟩ →
      w ∈ ExtPetal G q j := by
    intro j hjne w hw
    by_cases h0 : w ∈ ExtPetal G q i0
    · rw [hd_i0 w h0] at hw; split_ifs at hw with ha hb
      · have hv := congrArg Fin.val hw; dsimp at hv; have := j.isLt; omega
      · have hv := congrArg Fin.val hw; dsimp at hv; have := j.isLt; omega
      · have hv := congrArg Fin.val hw; dsimp at hv
        exact absurd (Fin.ext hv.symm) hjne
    · by_cases hF : w ∈ Flower G q
      · rcases Finset.mem_biUnion.mp hF with ⟨k, _, hwk⟩
        have hkne : k ≠ i0 := fun h => h0 (h ▸ hwk)
        rw [hd_other k hkne w hwk] at hw
        have hv := congrArg Fin.val hw; dsimp at hv
        have hkj : k = j := Fin.ext hv; exact hkj ▸ hwk
      · obtain ⟨t, rfl⟩ := hy_cov w hF
        rw [hd_y t] at hw; split_ifs at hw with ht0 ht13
        · have hv := congrArg Fin.val hw; dsimp at hv
          exact absurd (Fin.ext hv.symm) hjne
        · have hv := congrArg Fin.val hw; dsimp at hv; have := j.isLt; omega
        · have hv := congrArg Fin.val hw; dsimp at hv; have := j.isLt; omega
  have hcol_4_cases : ∀ w : Fin n, dFun w = ⟨4, by omega⟩ →
      w = y 1 ∨ w = y 3 ∨ (w ∈ Petal G q i0 ∧ G.Adj w (y 0) ∧ ¬ G.Adj w (y 3)) := by
    intro w hw
    by_cases h0 : w ∈ ExtPetal G q i0
    · rw [hd_i0 w h0] at hw; split_ifs at hw with ha hb
      · have hv := congrArg Fin.val hw; dsimp at hv; omega
      · rcases Finset.mem_insert.mp h0 with rfl | hS0
        · exact absurd ha hnqy0
        · exact Or.inr (Or.inr ⟨hS0, ha, hb⟩)
      · have hv := congrArg Fin.val hw; dsimp at hv; have := i0.isLt; omega
    · by_cases hF : w ∈ Flower G q
      · rcases Finset.mem_biUnion.mp hF with ⟨j, _, hwj⟩
        have hjne : j ≠ i0 := fun h => h0 (h ▸ hwj)
        rw [hd_other j hjne w hwj] at hw
        have hv := congrArg Fin.val hw; dsimp at hv; have := j.isLt; omega
      · obtain ⟨t, rfl⟩ := hy_cov w hF
        rw [hd_y t] at hw; split_ifs at hw with ht0 ht13
        · have hv := congrArg Fin.val hw; dsimp at hv; have := i0.isLt; omega
        · rcases ht13 with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · have hv := congrArg Fin.val hw; dsimp at hv; omega
  have hcol_5_cases : ∀ w : Fin n, dFun w = ⟨5, by omega⟩ →
      w = y 2 ∨ w = y 4 ∨ (w ∈ Petal G q i0 ∧ G.Adj w (y 0) ∧ G.Adj w (y 3)) := by
    intro w hw
    by_cases h0 : w ∈ ExtPetal G q i0
    · rw [hd_i0 w h0] at hw; split_ifs at hw with ha hb
      · rcases Finset.mem_insert.mp h0 with rfl | hS0
        · exact absurd ha hnqy0
        · exact Or.inr (Or.inr ⟨hS0, ha, hb⟩)
      · have hv := congrArg Fin.val hw; dsimp at hv; omega
      · have hv := congrArg Fin.val hw; dsimp at hv; have := i0.isLt; omega
    · by_cases hF : w ∈ Flower G q
      · rcases Finset.mem_biUnion.mp hF with ⟨j, _, hwj⟩
        have hjne : j ≠ i0 := fun h => h0 (h ▸ hwj)
        rw [hd_other j hjne w hwj] at hw
        have hv := congrArg Fin.val hw; dsimp at hv; have := j.isLt; omega
      · obtain ⟨t, rfl⟩ := hy_cov w hF
        rw [hd_y t] at hw; split_ifs at hw with ht0 ht13
        · have hv := congrArg Fin.val hw; dsimp at hv; have := i0.isLt; omega
        · have hv := congrArg Fin.val hw; dsimp at hv; omega
        · fin_cases t
          · exact absurd rfl ht0
          · exact absurd (Or.inl rfl) ht13
          · exact Or.inl rfl
          · exact absurd (Or.inr rfl) ht13
          · exact Or.inr (Or.inl rfl)
  apply hnot6
  refine ⟨Coloring.mk dFun ?_⟩
  intro a b hab heq
  have hval : (dFun a).val = (dFun b).val := congrArg Fin.val heq
  by_cases hlt4 : (dFun a).val < 4
  · let j : Fin 4 := ⟨(dFun a).val, hlt4⟩
    by_cases hji : j = i0
    · have h1 : dFun a = ⟨i0.val, by omega⟩ := Fin.ext (by dsimp only; exact congrArg Fin.val hji)
      have h2 : dFun b = ⟨i0.val, by omega⟩ := Fin.ext (by dsimp only; exact hval.symm.trans (congrArg Fin.val hji))
      rcases hcol_i0_cases a h1 with rfl | ⟨ha0, hna⟩ <;>
      rcases hcol_i0_cases b h2 with rfl | ⟨hb0, hnb⟩
      · exact hab.ne rfl
      · exact hnb hab.symm
      · exact hna hab
      · exact extPetal_isIndep G hK5 q hq_clq i0 ha0 hb0 hab
    · exact extPetal_isIndep G hK5 q hq_clq j
        (hcol_j_mem j hji a (Fin.ext rfl))
        (hcol_j_mem j hji b (Fin.ext hval.symm)) hab
  · have h45 : (dFun a).val = 4 ∨ (dFun a).val = 5 := by have := (dFun a).isLt; omega
    rcases h45 with h4 | h5
    · rcases hcol_4_cases a (Fin.ext h4) with rfl | rfl | ⟨haS, ha0, ha3⟩ <;>
      rcases hcol_4_cases b (Fin.ext (hval.symm.trans h4)) with rfl | rfl | ⟨hbS, hb0, hb3⟩
      · exact hab.ne rfl
      · rcases hy_edge 1 3 hab with h | h <;> simp at h
      · exact hno_consec b hbS 0 hb0 hab.symm
      · rcases hy_edge 3 1 hab with h | h <;> simp at h
      · exact hab.ne rfl
      · exact hb3 hab.symm
      · exact hno_consec a haS 0 ha0 hab
      · exact ha3 hab
      · exact extPetal_isIndep G hK5 q hq_clq i0
          (Finset.mem_insert.mpr (Or.inr haS)) (Finset.mem_insert.mpr (Or.inr hbS)) hab
    · rcases hcol_5_cases a (Fin.ext h5) with rfl | rfl | ⟨haS, ha0, ha3⟩ <;>
      rcases hcol_5_cases b (Fin.ext (hval.symm.trans h5)) with rfl | rfl | ⟨hbS, hb0, hb3⟩
      · exact hab.ne rfl
      · rcases hy_edge 2 4 hab with h | h <;> simp at h
      · exact hno_consec b hbS 2 hab.symm hb3
      · rcases hy_edge 4 2 hab with h | h <;> simp at h
      · exact hab.ne rfl
      · exact hno_consec b hbS 4 hab.symm hb0
      · exact hno_consec a haS 2 hab ha3
      · exact hno_consec a haS 4 hab ha0
      · exact extPetal_isIndep G hK5 q hq_clq i0
          (Finset.mem_insert.mpr (Or.inr haS)) (Finset.mem_insert.mpr (Or.inr hbS)) hab

end Erdos628Tihany35Omega4C5
