import Mathlib

/-!
# Erdős Problem #628 — `K_4`-Free Double-Critical Order via `C_5`-Clones: `24k ≤ 7n + 14`

Self-contained (no `AES` hypothesis), all-`k`, all-`n` improvement of `File #91`'s `16k ≤ 5n`.

For a vertex `u` of minimum degree `δ` in a `K_4`-free graph `G` with `¬ G.Colorable (k - 1)`,
the neighbourhood `N(u)` is triangle-free with internal minimum degree `≥ δ - 1 - |B(u)|`, and
exactly one of three things happens:

1. **`N(u)` bipartite** (`File #91`): `G[B(u)]` is not `(k - 3)`-colourable, so `δ + 3k ≤ n + 12`.
2. **`N(u)` contains a closed `5`-walk `c`** (`C_5`-clone colouring, new): every vertex of `N(u)`
   sees at most `2` positions of `c`, and the vertices seeing two positions (the *clones* `W`) are
   properly `3`-coloured by `0, 1, 0, 1, 2`. Hence `G - W` is not `(k - 4)`-colourable, so
   `|V \ W| ≥ 3k - 16` (`K_4`-free `χ ≤ (m + 7)/3`), while double counting gives
   `5(δ - 1 - |B|) ≤ |W| + δ`. Together: **`9δ + 3k ≤ 6n + 16`**.
3. **Otherwise** `N(u)` has odd girth `≥ 7` (Andrásfai, `r = 3`, new self-contained proof):
   `7(δ - 1 - |B|) ≤ 2δ`, i.e. **`12δ ≤ 7n`**.

Main results:
- **`dc_K4_free_order_three_way`** (all `k ≥ 4`, all `n`, any `K_4`-free `G` with `χ ≥ k`):
  `12δ ≤ 7n ∨ 9δ + 3k ≤ 6n + 16 ∨ δ + 3k ≤ n + 12`.
- **`dc_K4_free_all_k_ge8_24k_le_7n_add_14`** (all `k ≥ 8`, `δ ≥ 2k` from `File #78`):
  **`24k ≤ 7n + 14`** (`n ≥ 33` at `k = 10`, `n ≥ 69` at `k = 20`; asymptotically `3.43k` vs `3.2k`).
- **`dc_K4_free_all_k_ge38_24k_le_7n`**: **`24k ≤ 7n`** for all `k ≥ 38`.

This beats the Häggkvist (1982) target `8n ≥ 13δ` (`3.25k`) without needing Häggkvist's theorem.

Pure-math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628K4FreeC5Clone

/-! ## Part 1 — Ramsey and `K_4`-free colouring bounds (verbatim from `File #91`) -/

/-- Self-contained `R(3, 3) ≤ 6`: every triangle-free induced subset of size `≥ 6` has an
independent triple. -/
lemma ramsey_3_3_ind {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hS : 6 ≤ S.card)
    (htf : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, G.Adj x y → G.Adj x z → ¬ G.Adj y z) :
    ∃ I ⊆ S, I.card = 3 ∧ ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS
  obtain ⟨v, hvT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  let N := (T.erase v).filter (G.Adj v)
  let M := (T.erase v).filter (fun w => ¬ G.Adj v w)
  have hsum : N.card + M.card = 5 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := T.erase v) (p := G.Adj v)
    rw [Finset.card_erase_of_mem hvT, hTcard] at h1; exact h1
  by_cases hN3 : 3 ≤ N.card
  · obtain ⟨I, hIN, hIcard⟩ := Finset.exists_subset_card_eq hN3
    refine ⟨I, hIN.trans ((Finset.filter_subset _ _).trans ((Finset.erase_subset _ _).trans hTS)), hIcard, ?_⟩
    intro x hx y hy hxy
    have hxN := Finset.mem_filter.mp (hIN hx)
    have hyN := Finset.mem_filter.mp (hIN hy)
    exact htf v (hTS hvT) x (hTS (Finset.mem_of_mem_erase hxN.1))
      y (hTS (Finset.mem_of_mem_erase hyN.1)) hxN.2 hyN.2 hxy
  · have hM3 : 3 ≤ M.card := by omega
    obtain ⟨M3, hM3M, hM3card⟩ := Finset.exists_subset_card_eq hM3
    obtain ⟨a, b, c, hab, hac, hbc, hM3eq⟩ := Finset.card_eq_three.mp hM3card
    have hmem : ∀ x, x ∈ ({a, b, c} : Finset (Fin n)) → x ∈ T.erase v ∧ ¬ G.Adj v x := by
      intro x hx; rw [← hM3eq] at hx; exact Finset.mem_filter.mp (hM3M hx)
    obtain ⟨haT, hna⟩ := hmem a (by simp)
    obtain ⟨hbT, hnb⟩ := hmem b (by simp)
    obtain ⟨hcT, hnc⟩ := hmem c (by simp)
    have mk_ind : ∀ x y : Fin n, x ≠ y → x ∈ T.erase v → y ∈ T.erase v →
        ¬ G.Adj v x → ¬ G.Adj v y → ¬ G.Adj x y →
        ∃ I ⊆ S, I.card = 3 ∧ ∀ p ∈ I, ∀ q ∈ I, ¬ G.Adj p q := fun x y hxy hxT hyT hnx hny hnxy => by
      refine ⟨{v, x, y}, ?_, ?_, ?_⟩
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hTS hvT
        · exact hTS (Finset.mem_of_mem_erase hxT)
        · exact hTS (Finset.mem_of_mem_erase hyT)
      · rw [Finset.card_insert_of_notMem, Finset.card_pair hxy]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(Finset.mem_erase.mp hxT).1.symm, (Finset.mem_erase.mp hyT).1.symm⟩
      · intro p hp q hq hpq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
        · exact G.loopless.irrefl _ hpq
        · exact hnx hpq
        · exact hny hpq
        · exact hnx hpq.symm
        · exact G.loopless.irrefl _ hpq
        · exact hnxy hpq
        · exact hny hpq.symm
        · exact hnxy hpq.symm
        · exact G.loopless.irrefl _ hpq
    by_cases h1 : G.Adj a b
    · by_cases h2 : G.Adj a c
      · by_cases h3 : G.Adj b c
        · exact (htf a (hTS (Finset.mem_of_mem_erase haT)) b (hTS (Finset.mem_of_mem_erase hbT))
            c (hTS (Finset.mem_of_mem_erase hcT)) h1 h2 h3).elim
        · exact mk_ind b c hbc hbT hcT hnb hnc h3
      · exact mk_ind a c hac haT hcT hna hnc h2
    · exact mk_ind a b hab haT hbT hna hnb h1

/-- Parity of degree sum on any finite subset: `∑ v ∈ T, |{w ∈ T : G.Adj v w}|` is even. -/
private lemma even_sum_deg {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) :
    Even (∑ v ∈ T, (T.filter (G.Adj v)).card) := by
  have h := (G.induce (T : Set (Fin n))).sum_degrees_eq_twice_card_edges
  have heq : ∑ v ∈ T, (T.filter (G.Adj v)).card =
      ∑ x : ↥(T : Set (Fin n)), (G.induce (T : Set (Fin n))).degree x := by
    rw [← Finset.sum_attach T (fun v => (T.filter (G.Adj v)).card)]
    refine Finset.sum_bij (fun x _ => ⟨x.1, x.2⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext (congrArg Subtype.val h))
      (fun y _ => ⟨⟨y.1, y.2⟩, Finset.mem_attach _ _, rfl⟩) fun x _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).1⟩) ?_ ?_ ?_
    · intro w hw; simp [(Finset.mem_filter.mp hw).2]
    · intro w₁ _ w₂ _ h; exact congrArg Subtype.val h
    · intro y hy; exact ⟨y.1, Finset.mem_filter.mpr ⟨y.2, by simpa using hy⟩, rfl⟩
  rw [heq, h]; exact ⟨_, by ring⟩

/-- Self-contained `R(3, 4) ≤ 9`: every `K_4`-free induced subset of size `≥ 9` contains an
independent triple. -/
lemma ramsey_3_4_ind {n : ℕ} (G : SimpleGraph (Fin n))
    (hK4 : ∀ a b c d : Fin n, G.Adj a b → G.Adj a c → G.Adj a d →
      G.Adj b c → G.Adj b d → ¬ G.Adj c d)
    (S : Finset (Fin n)) (hS : 9 ≤ S.card) :
    ∃ I ⊆ S, I.card = 3 ∧ ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS
  by_contra hno
  have hall5 : ∀ v ∈ T, (T.filter (G.Adj v)).card = 5 := fun v hvT => by
    let N := T.filter (G.Adj v)
    let M := (T.erase v).filter (fun w => ¬ G.Adj v w)
    have hN_eq : (T.erase v).filter (G.Adj v) = N := by
      ext w; simp only [N, Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h2.ne.symm, h1⟩, h2⟩⟩
    have hsum : N.card + M.card = 8 := by
      have h1 := Finset.card_filter_add_card_filter_not (s := T.erase v) (p := G.Adj v)
      rw [hN_eq, Finset.card_erase_of_mem hvT, hTcard] at h1; exact h1
    have hN_le5 : N.card ≤ 5 := by
      by_contra h6
      have hNtf : ∀ x ∈ N, ∀ y ∈ N, ∀ z ∈ N, G.Adj x y → G.Adj x z → ¬ G.Adj y z :=
        fun x hx y hy z hz hxy hxz hyz =>
          hK4 v x y z (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
            (Finset.mem_filter.mp hz).2 hxy hxz hyz
      obtain ⟨I, hIN, hIcard, hIind⟩ := ramsey_3_3_ind G N (by omega) hNtf
      exact hno ⟨I, hIN.trans ((Finset.filter_subset _ _).trans hTS), hIcard, hIind⟩
    have hM_clq : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → G.Adj x y := fun x hx y hy hxy => by
      by_contra hnxy
      have hx' := Finset.mem_filter.mp hx; have hy' := Finset.mem_filter.mp hy
      refine hno ⟨{v, x, y}, ?_, ?_, ?_⟩
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hTS hvT
        · exact hTS (Finset.mem_of_mem_erase hx'.1)
        · exact hTS (Finset.mem_of_mem_erase hy'.1)
      · rw [Finset.card_insert_of_notMem, Finset.card_pair hxy]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(Finset.mem_erase.mp hx'.1).1.symm, (Finset.mem_erase.mp hy'.1).1.symm⟩
      · intro p hp q hq hpq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
        · exact G.loopless.irrefl _ hpq
        · exact hx'.2 hpq
        · exact hy'.2 hpq
        · exact hx'.2 hpq.symm
        · exact G.loopless.irrefl _ hpq
        · exact hnxy hpq
        · exact hy'.2 hpq.symm
        · exact hnxy hpq.symm
        · exact G.loopless.irrefl _ hpq
    have hM_le3 : M.card ≤ 3 := by
      by_contra h4
      obtain ⟨M4, hM4M, hM4card⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ M.card)
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < M4.card)
      have ha1 := Finset.card_erase_of_mem ha; rw [hM4card] at ha1
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (M4.erase a).card)
      have hb1 := Finset.card_erase_of_mem hb; rw [ha1] at hb1
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((M4.erase a).erase b).card)
      have hc1 := Finset.card_erase_of_mem hc; rw [hb1] at hc1
      obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < (((M4.erase a).erase b).erase c).card)
      have hbc : b ≠ c := (Finset.mem_erase.mp hc).1.symm
      have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
      have hac : a ≠ c := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1.symm
      have hcd : c ≠ d := (Finset.mem_erase.mp hd).1.symm
      have hbd : b ≠ d := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hd)).1.symm
      have had : a ≠ d := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd))).1.symm
      have haM := hM4M ha
      have hbM := hM4M (Finset.mem_of_mem_erase hb)
      have hcM := hM4M (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))
      have hdM := hM4M (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd)))
      exact hK4 a b c d (hM_clq a haM b hbM hab) (hM_clq a haM c hcM hac) (hM_clq a haM d hdM had)
        (hM_clq b hbM c hcM hbc) (hM_clq b hbM d hdM hbd) (hM_clq c hcM d hdM hcd)
    show N.card = 5; omega
  have hev := even_sum_deg G T
  have hsum45 : ∑ v ∈ T, (T.filter (G.Adj v)).card = 45 := by
    calc ∑ v ∈ T, (T.filter (G.Adj v)).card = ∑ _v ∈ T, 5 := Finset.sum_congr rfl hall5
      _ = T.card * 5 := by simp
      _ = 45 := by rw [hTcard]
  rw [hsum45] at hev
  obtain ⟨r, hr⟩ := hev; omega

/-- Helper: extend a `c`-coloring of `S \ I` (where `I ⊆ S` is independent) to a `(c + 1)`-coloring of `S`. -/
private lemma colorable_add_ind {n c : ℕ} (G : SimpleGraph (Fin n)) (S I : Finset (Fin n))
    (_hIS : I ⊆ S) (hIind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hcol : (G.induce ((S \ I : Finset (Fin n)) : Set (Fin n))).Colorable c) :
    (G.induce (S : Set (Fin n))).Colorable (c + 1) := by
  obtain ⟨f⟩ := hcol
  refine ⟨Coloring.mk (fun x =>
    if hx : x.1 ∈ I then ⟨c, by omega⟩
    else ⟨(f ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩).val, by omega⟩) ?_⟩
  intro x y hxy heq
  by_cases hx : x.1 ∈ I <;> by_cases hy : y.1 ∈ I
  · exact hIind x.1 hx y.1 hy hxy
  · rw [dif_pos hx, dif_neg hy] at heq
    have := (f ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩).isLt
    have hv := congrArg Fin.val heq; dsimp at hv; omega
  · rw [dif_neg hx, dif_pos hy] at heq
    have := (f ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩).isLt
    have hv := congrArg Fin.val heq; dsimp at hv; omega
  · rw [dif_neg hx, dif_neg hy] at heq
    have hv := congrArg Fin.val heq; dsimp at hv
    exact f.valid (show (G.induce _).Adj ⟨x.1, _⟩ ⟨y.1, _⟩ from hxy) (Fin.ext hv)

/-- Every `K_4`-free subset of size `≤ 3` is `3`-colorable. -/
private lemma colorable_of_card_le {n c : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hS : S.card ≤ c) : (G.induce (S : Set (Fin n))).Colorable c := by
  let e : ↥(S : Set (Fin n)) ≃ Fin S.card := Fintype.equivFinOfCardEq (by simp)
  exact ⟨Coloring.mk (fun x => ⟨(e x).val, by have := (e x).isLt; omega⟩) (by
    intro x y hxy heq
    have : e x = e y := Fin.ext (Fin.mk.inj heq)
    exact (G.loopless.irrefl _ (by rw [e.injective this] at hxy; exact hxy)))⟩

/-- Every `K_4`-free subset of size `≤ 5` is `3`-colorable. -/
private lemma K4_free_card_le5_colorable3 {n : ℕ} (G : SimpleGraph (Fin n))
    (hK4 : ∀ a b c d : Fin n, G.Adj a b → G.Adj a c → G.Adj a d →
      G.Adj b c → G.Adj b d → ¬ G.Adj c d)
    (S : Finset (Fin n)) (hS : S.card ≤ 5) :
    (G.induce (S : Set (Fin n))).Colorable 3 := by
  by_cases h3 : S.card ≤ 3
  · exact colorable_of_card_le G S h3
  by_cases h4 : S.card = 4
  · obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have h1 := Finset.card_erase_of_mem haS; rw [h4] at h1
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase a).card)
    have h2 := Finset.card_erase_of_mem hb; rw [h1] at h2
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase a).erase b).card)
    have h3' := Finset.card_erase_of_mem hc; rw [h2] at h3'
    obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < (((S.erase a).erase b).erase c).card)
    have hbS := Finset.mem_of_mem_erase hb
    have hcS := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
    have hdS := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd))
    have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
    have hbc : b ≠ c := (Finset.mem_erase.mp hc).1.symm
    have hac : a ≠ c := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1.symm
    have hcd : c ≠ d := (Finset.mem_erase.mp hd).1.symm
    have hbd : b ≠ d := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hd)).1.symm
    have had : a ≠ d := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd))).1.symm
    have hex : ∃ x y, x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ ¬ G.Adj x y := by
      by_contra hno; push Not at hno
      exact hK4 a b c d (hno a b haS hbS hab) (hno a c haS hcS hac) (hno a d haS hdS had)
        (hno b c hbS hcS hbc) (hno b d hbS hdS hbd) (hno c d hcS hdS hcd)
    obtain ⟨x, y, hxS, hyS, hxy, hnxy⟩ := hex
    have hI : ({x, y} : Finset (Fin n)) ⊆ S := by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
    have hIind : ∀ p ∈ ({x, y} : Finset (Fin n)), ∀ q ∈ ({x, y} : Finset (Fin n)), ¬ G.Adj p q := by
      intro p hp q hq hpq; simp at hp hq; rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact G.loopless.irrefl _ hpq
      · exact hnxy hpq
      · exact hnxy hpq.symm
      · exact G.loopless.irrefl _ hpq
    have hrem : (S \ {x, y}).card = 2 := by
      rw [Finset.card_sdiff_of_subset hI, h4, Finset.card_pair hxy]
    exact colorable_add_ind G S {x, y} hI hIind (colorable_of_card_le G (S \ {x, y}) (by omega))
  · have h5 : S.card = 5 := by omega
    obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have h1 := Finset.card_erase_of_mem haS; rw [h5] at h1
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase a).card)
    have hbS := Finset.mem_of_mem_erase hb; have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
    have h2 := Finset.card_erase_of_mem hb; rw [h1] at h2
    have hex : ∃ x y, x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ ¬ G.Adj x y := by
      by_contra hno; push Not at hno
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase a).erase b).card)
      have h3' := Finset.card_erase_of_mem hc; rw [h2] at h3'
      obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < (((S.erase a).erase b).erase c).card)
      have hcS := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
      have hdS := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd))
      have hac : a ≠ c := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1.symm
      have hbc : b ≠ c := (Finset.mem_erase.mp hc).1.symm
      have hcd : c ≠ d := (Finset.mem_erase.mp hd).1.symm
      have hbd : b ≠ d := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hd)).1.symm
      have had : a ≠ d := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd))).1.symm
      exact hK4 a b c d (hno a b haS hbS hab) (hno a c haS hcS hac) (hno a d haS hdS had)
        (hno b c hbS hcS hbc) (hno b d hbS hdS hbd) (hno c d hcS hdS hcd)
    obtain ⟨x, y, hxS, hyS, hxy, hnxy⟩ := hex
    let R := S \ {x, y}
    have hxyS : ({x, y} : Finset (Fin n)) ⊆ S := by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
    have hRcard : R.card = 3 := by rw [Finset.card_sdiff_of_subset hxyS, h5, Finset.card_pair hxy]
    obtain ⟨p, q, r, hpq, hpr, hqr, hReq⟩ := Finset.card_eq_three.mp hRcard
    have hRmem : ∀ z, z ∈ ({p, q, r} : Finset (Fin n)) → z ∈ S ∧ z ≠ x ∧ z ≠ y := fun z hz => by
      rw [← hReq] at hz; obtain ⟨h1', h2'⟩ := Finset.mem_sdiff.mp hz; simp at h2'; exact ⟨h1', h2'.1, h2'.2⟩
    obtain ⟨hpS, hpx, hpy⟩ := hRmem p (by simp)
    obtain ⟨hqS, hqx, hqy⟩ := hRmem q (by simp)
    obtain ⟨hrS, hrx, hry⟩ := hRmem r (by simp)
    have mk_pair_col : ∀ u₁ u₂ v₁ v₂ w : Fin n,
        u₁ ∈ S → u₂ ∈ S → v₁ ∈ S → v₂ ∈ S → w ∈ S →
        ¬ G.Adj u₁ u₂ → ¬ G.Adj v₁ v₂ →
        (∀ z ∈ S, z = u₁ ∨ z = u₂ ∨ z = v₁ ∨ z = v₂ ∨ z = w) →
        (G.induce (S : Set (Fin n))).Colorable 3 := by
      intro u₁ u₂ v₁ v₂ w _ _ _ _ _ hu hv hcov
      refine ⟨Coloring.mk (fun z =>
        if z.1 = u₁ ∨ z.1 = u₂ then 0 else if z.1 = v₁ ∨ z.1 = v₂ then 1 else 2) ?_⟩
      intro s t hst heq
      have hst' : G.Adj s.1 t.1 := hst
      have hstne : s.1 ≠ t.1 := hst'.ne
      by_cases hs0 : s.1 = u₁ ∨ s.1 = u₂
      · rw [if_pos hs0] at heq
        by_cases ht0 : t.1 = u₁ ∨ t.1 = u₂
        · rcases hs0 with hs1 | hs1 <;> rcases ht0 with ht1 | ht1
          · exact hstne (hs1.trans ht1.symm)
          · rw [hs1, ht1] at hst'; exact hu hst'
          · rw [hs1, ht1] at hst'; exact hu hst'.symm
          · exact hstne (hs1.trans ht1.symm)
        · rw [if_neg ht0] at heq; split_ifs at heq <;> exact absurd heq (by decide)
      · rw [if_neg hs0] at heq
        by_cases ht0 : t.1 = u₁ ∨ t.1 = u₂
        · rw [if_pos ht0] at heq; split_ifs at heq <;> exact absurd heq (by decide)
        · rw [if_neg ht0] at heq
          by_cases hs1 : s.1 = v₁ ∨ s.1 = v₂
          · rw [if_pos hs1] at heq
            by_cases ht1 : t.1 = v₁ ∨ t.1 = v₂
            · rcases hs1 with h1' | h1' <;> rcases ht1 with h2' | h2'
              · exact hstne (h1'.trans h2'.symm)
              · rw [h1', h2'] at hst'; exact hv hst'
              · rw [h1', h2'] at hst'; exact hv hst'.symm
              · exact hstne (h1'.trans h2'.symm)
            · rw [if_neg ht1] at heq; exact absurd heq (by decide)
          · rw [if_neg hs1] at heq
            by_cases ht1 : t.1 = v₁ ∨ t.1 = v₂
            · rw [if_pos ht1] at heq; exact absurd heq (by decide)
            · have hsw : s.1 = w := by
                rcases hcov s.1 s.2 with h | h | h | h | h
                · exact (hs0 (Or.inl h)).elim
                · exact (hs0 (Or.inr h)).elim
                · exact (hs1 (Or.inl h)).elim
                · exact (hs1 (Or.inr h)).elim
                · exact h
              have htw : t.1 = w := by
                rcases hcov t.1 t.2 with h | h | h | h | h
                · exact (ht0 (Or.inl h)).elim
                · exact (ht0 (Or.inr h)).elim
                · exact (ht1 (Or.inl h)).elim
                · exact (ht1 (Or.inr h)).elim
                · exact h
              exact hstne (hsw.trans htw.symm)
    have hcov_all : ∀ z ∈ S, z = x ∨ z = y ∨ z = p ∨ z = q ∨ z = r := fun z hz => by
      by_cases hzx : z = x; · exact Or.inl hzx
      by_cases hzy : z = y; · exact Or.inr (Or.inl hzy)
      have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨hz, by simp [hzx, hzy]⟩
      rw [hReq] at hzR; simp at hzR; exact Or.inr (Or.inr hzR)
    by_cases hpq_e : G.Adj p q
    · by_cases hpr_e : G.Adj p r
      · by_cases hqr_e : G.Adj q r
        · -- `R = {p, q, r}` is a triangle; `x` misses one, `y` misses one!
          have hx_miss : ¬ G.Adj x p ∨ ¬ G.Adj x q ∨ ¬ G.Adj x r := by
            by_contra ha; push Not at ha; exact hK4 x p q r ha.1 ha.2.1 ha.2.2 hpq_e hpr_e hqr_e
          have hy_miss : ¬ G.Adj y p ∨ ¬ G.Adj y q ∨ ¬ G.Adj y r := by
            by_contra ha; push Not at ha; exact hK4 y p q r ha.1 ha.2.1 ha.2.2 hpq_e hpr_e hqr_e
          have mk_same : ∀ u v w : Fin n, u ∈ S → v ∈ S → w ∈ S →
              ¬ G.Adj x u → ¬ G.Adj y u →
              (∀ z ∈ S, z = x ∨ z = y ∨ z = u ∨ z = v ∨ z = w) →
              (G.induce (S : Set (Fin n))).Colorable 3 := by
            intro u v w _ _ _ hnxu hnyu hc
            refine ⟨Coloring.mk (fun z => if z.1 = x ∨ z.1 = y ∨ z.1 = u then 0 else if z.1 = v then 1 else 2) ?_⟩
            intro s t hst heq
            have hst' : G.Adj s.1 t.1 := hst
            have hne : s.1 ≠ t.1 := hst'.ne
            by_cases hs0 : s.1 = x ∨ s.1 = y ∨ s.1 = u
            · rw [if_pos hs0] at heq
              by_cases ht0 : t.1 = x ∨ t.1 = y ∨ t.1 = u
              · rcases hs0 with h1' | h1' | h1' <;> rcases ht0 with h2' | h2' | h2'
                · exact hne (h1'.trans h2'.symm)
                · rw [h1', h2'] at hst'; exact hnxy hst'
                · rw [h1', h2'] at hst'; exact hnxu hst'
                · rw [h1', h2'] at hst'; exact hnxy hst'.symm
                · exact hne (h1'.trans h2'.symm)
                · rw [h1', h2'] at hst'; exact hnyu hst'
                · rw [h1', h2'] at hst'; exact hnxu hst'.symm
                · rw [h1', h2'] at hst'; exact hnyu hst'.symm
                · exact hne (h1'.trans h2'.symm)
              · rw [if_neg ht0] at heq; split_ifs at heq <;> exact absurd heq (by decide)
            · rw [if_neg hs0] at heq
              by_cases ht0 : t.1 = x ∨ t.1 = y ∨ t.1 = u
              · rw [if_pos ht0] at heq; split_ifs at heq <;> exact absurd heq (by decide)
              · rw [if_neg ht0] at heq
                by_cases hsv : s.1 = v
                · rw [if_pos hsv] at heq
                  by_cases htv : t.1 = v
                  · exact hne (hsv.trans htv.symm)
                  · rw [if_neg htv] at heq; exact absurd heq (by decide)
                · rw [if_neg hsv] at heq
                  by_cases htv : t.1 = v
                  · rw [if_pos htv] at heq; exact absurd heq (by decide)
                  · have hsw : s.1 = w := by
                      rcases hc s.1 s.2 with h | h | h | h | h
                      · exact (hs0 (Or.inl h)).elim
                      · exact (hs0 (Or.inr (Or.inl h))).elim
                      · exact (hs0 (Or.inr (Or.inr h))).elim
                      · exact (hsv h).elim
                      · exact h
                    have htw : t.1 = w := by
                      rcases hc t.1 t.2 with h | h | h | h | h
                      · exact (ht0 (Or.inl h)).elim
                      · exact (ht0 (Or.inr (Or.inl h))).elim
                      · exact (ht0 (Or.inr (Or.inr h))).elim
                      · exact (htv h).elim
                      · exact h
                    exact hne (hsw.trans htw.symm)
          let cov_perm : ∀ {a₁ a₂ a₃ : Fin n},
              (∀ z ∈ S, z = x ∨ z = y ∨ z = a₁ ∨ z = a₂ ∨ z = a₃) →
              (∀ z ∈ S, z = x ∨ z = y ∨ z = a₁ ∨ z = a₃ ∨ z = a₂) := fun hc z hz => by
            rcases hc z hz with h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          let cov_swap2 : ∀ {a₁ a₂ a₃ : Fin n},
              (∀ z ∈ S, z = x ∨ z = y ∨ z = a₁ ∨ z = a₂ ∨ z = a₃) →
              (∀ z ∈ S, z = x ∨ z = a₁ ∨ z = y ∨ z = a₂ ∨ z = a₃) := fun hc z hz => by
            rcases hc z hz with h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
          have hc_qpr : ∀ z ∈ S, z = x ∨ z = y ∨ z = q ∨ z = p ∨ z = r := fun z hz => by
            rcases hcov_all z hz with h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
          have hc_rpq : ∀ z ∈ S, z = x ∨ z = y ∨ z = r ∨ z = p ∨ z = q := fun z hz => by
            rcases hcov_all z hz with h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
            · exact Or.inr (Or.inr (Or.inl h))
          rcases hx_miss with hxp | hxq | hxr <;> rcases hy_miss with hyp | hyq | hyr
          · exact mk_same p q r hpS hqS hrS hxp hyp hcov_all
          · exact mk_pair_col x p y q r hxS hpS hyS hqS hrS hxp hyq (cov_swap2 hcov_all)
          · exact mk_pair_col x p y r q hxS hpS hyS hrS hqS hxp hyr (cov_swap2 (cov_perm hcov_all))
          · exact mk_pair_col x q y p r hxS hqS hyS hpS hrS hxq hyp (cov_swap2 hc_qpr)
          · exact mk_same q p r hqS hpS hrS hxq hyq hc_qpr
          · exact mk_pair_col x q y r p hxS hqS hyS hrS hpS hxq hyr (cov_swap2 (cov_perm hc_qpr))
          · exact mk_pair_col x r y p q hxS hrS hyS hpS hqS hxr hyp (cov_swap2 hc_rpq)
          · exact mk_pair_col x r y q p hxS hrS hyS hqS hpS hxr hyq (cov_swap2 (cov_perm hc_rpq))
          · exact mk_same r p q hrS hpS hqS hxr hyr hc_rpq
        · exact mk_pair_col x y q r p hxS hyS hqS hrS hpS hnxy hqr_e (fun z hz => by
            rcases hcov_all z hz with h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact mk_pair_col x y p r q hxS hyS hpS hrS hqS hnxy hpr_e (fun z hz => by
          rcases hcov_all z hz with h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact mk_pair_col x y p q r hxS hyS hpS hqS hrS hnxy hpq_e hcov_all

/-- **Lemma (`K4_free_colorable_bound`)**: Every `K_4`-free induced subgraph on `m` vertices is
`((m + 7) / 3)`-colorable! (Strong induction on `m` via `R(3, 4) ≤ 9`.) -/
theorem K4_free_colorable_bound {n : ℕ} (G : SimpleGraph (Fin n))
    (hK4 : ∀ a b c d : Fin n, G.Adj a b → G.Adj a c → G.Adj a d →
      G.Adj b c → G.Adj b d → ¬ G.Adj c d)
    (S : Finset (Fin n)) :
    (G.induce (S : Set (Fin n))).Colorable ((S.card + 7) / 3) := by
  have hmain : ∀ m : ℕ, ∀ T : Finset (Fin n), T.card = m →
      (G.induce (T : Set (Fin n))).Colorable ((m + 7) / 3) := by
    intro m; induction m using Nat.strong_induction_on with
    | h m ih =>
      intro T hT
      by_cases hm2 : m ≤ 2
      · exact colorable_of_card_le G T (by omega)
      by_cases hm5 : m ≤ 5
      · exact (K4_free_card_le5_colorable3 G hK4 T (by omega)).mono (by omega)
      by_cases hm8 : m ≤ 8
      · obtain ⟨a, haT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
        have h1 := Finset.card_erase_of_mem haT; rw [hT] at h1
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (T.erase a).card)
        have h2 := Finset.card_erase_of_mem hb; rw [h1] at h2
        obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((T.erase a).erase b).card)
        have h3 := Finset.card_erase_of_mem hc; rw [h2] at h3
        obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < (((T.erase a).erase b).erase c).card)
        have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
        have hbc : b ≠ c := (Finset.mem_erase.mp hc).1.symm
        have hac : a ≠ c := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1.symm
        have hcd : c ≠ d := (Finset.mem_erase.mp hd).1.symm
        have hbd : b ≠ d := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hd)).1.symm
        have had : a ≠ d := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd))).1.symm
        have hbT := Finset.mem_of_mem_erase hb
        have hcT := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
        have hdT := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd))
        have hex : ∃ x y, x ∈ T ∧ y ∈ T ∧ x ≠ y ∧ ¬ G.Adj x y := by
          by_contra hno; push Not at hno
          exact hK4 a b c d (hno a b haT hbT hab) (hno a c haT hcT hac) (hno a d haT hdT had)
            (hno b c hbT hcT hbc) (hno b d hbT hdT hbd) (hno c d hcT hdT hcd)
        obtain ⟨x, y, hxT, hyT, hxy, hnxy⟩ := hex
        have hI : ({x, y} : Finset (Fin n)) ⊆ T := by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
        have hIind : ∀ p ∈ ({x, y} : Finset (Fin n)), ∀ q ∈ ({x, y} : Finset (Fin n)), ¬ G.Adj p q := by
          intro p hp q hq hpq; simp at hp hq; rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
          · exact G.loopless.irrefl _ hpq
          · exact hnxy hpq
          · exact hnxy hpq.symm
          · exact G.loopless.irrefl _ hpq
        have hrem : (T \ {x, y}).card = m - 2 := by
          rw [Finset.card_sdiff_of_subset hI, hT, Finset.card_pair hxy]
        by_cases hm7 : m ≤ 7
        · exact (colorable_add_ind G T {x, y} hI hIind
            (K4_free_card_le5_colorable3 G hK4 (T \ {x, y}) (by omega))).mono (by omega)
        · have hsub := ih (m - 2) (by omega) (T \ {x, y}) hrem
          exact (colorable_add_ind G T {x, y} hI hIind hsub).mono (by omega)
      · obtain ⟨I, hIT, hIcard, hIind⟩ := ramsey_3_4_ind G hK4 T (by omega)
        have hrem : (T \ I).card = m - 3 := by
          rw [Finset.card_sdiff_of_subset hIT, hT, hIcard]
        have hsub := ih (m - 3) (by omega) (T \ I) hrem
        exact (colorable_add_ind G T I hIT hIind hsub).mono (by omega)
  exact hmain S.card S rfl

/-- **Main Theorem 1 (`dc_K4_free_bipartite_Nu_order_ge`)** (All `k ≥ 4`, all `n ∈ ℕ`!):
In ANY `K_4`-free graph `G` with `¬ G.Colorable (k - 1)`, if vertex `u` has bipartite `G[N(u)]`,
then **`deg(u) + 3 * k - 12 ≤ n`**! -/
theorem dc_K4_free_bipartite_Nu_order_ge {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hK4 : ∀ a b c d : Fin n, G.Adj a b → G.Adj a c → G.Adj a d →
      G.Adj b c → G.Adj b d → ¬ G.Adj c d)
    (hnot : ¬ G.Colorable (k - 1))
    (u : Fin n) (A B' : Finset (Fin n))
    (hcov : A ∪ B' = Finset.univ.filter (G.Adj u))
    (hAi : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ¬ G.Adj a₁ a₂)
    (hB'i : ∀ b₁ ∈ B', ∀ b₂ ∈ B', ¬ G.Adj b₁ b₂) :
    (Finset.univ.filter (G.Adj u)).card + 3 * k - 12 ≤ n := by
  let Nu := Finset.univ.filter (G.Adj u)
  let B := Finset.univ \ insert u Nu
  have hpart : Nu.card + B.card + 1 = n := by
    have hnu : u ∉ Nu := by simp [Nu]
    have h1 := Finset.card_sdiff_of_subset (Finset.subset_univ (insert u Nu))
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem hnu] at h1
    have hle : Nu.card + 1 ≤ n := by
      have := Finset.card_le_card (Finset.subset_univ (insert u Nu))
      rwa [Finset.card_insert_of_notMem hnu, Finset.card_univ, Fintype.card_fin] at this
    change Nu.card + (Finset.univ \ insert u Nu).card + 1 = n; omega
  have hB_not : ¬ (G.induce (B : Set (Fin n))).Colorable (k - 3) := fun ⟨f⟩ => by
    apply hnot
    refine ⟨Coloring.mk (fun x =>
      if x ∈ A then ⟨k - 3, by omega⟩
      else if x ∈ B' then ⟨k - 2, by omega⟩
      else if hxB : x ∈ B then ⟨(f ⟨x, hxB⟩).val, by omega⟩
      else ⟨0, by omega⟩) ?_⟩
    intro x y hxy heq
    have hmem_case : ∀ z : Fin n, z ∉ A → z ∉ B' → z ∉ B → z = u := fun z hA hB' hB => by
      by_contra hzu
      have hzN : z ∈ Finset.univ.filter (G.Adj u) := by
        by_contra hzn
        exact hB (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hzu, hzn, Nu]⟩)
      rw [← hcov] at hzN
      rcases Finset.mem_union.mp hzN with h | h
      · exact hA h
      · exact hB' h
    have hnu_not_B : ∀ z : Fin n, z = u → ∀ w : Fin n, G.Adj z w → w ∈ A ∨ w ∈ B' := fun z hzu w hzw => by
      subst hzu
      have : w ∈ Finset.univ.filter (G.Adj z) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzw⟩
      rw [← hcov] at this; exact Finset.mem_union.mp this
    by_cases hxA : x ∈ A
    · rw [if_pos hxA] at heq
      by_cases hyA : y ∈ A
      · exact hAi x hxA y hyA hxy
      · rw [if_neg hyA] at heq
        by_cases hyB' : y ∈ B'
        · rw [if_pos hyB'] at heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
        · rw [if_neg hyB'] at heq
          by_cases hyB : y ∈ B
          · rw [dif_pos hyB] at heq; have hv := congrArg Fin.val heq; dsimp at hv
            have := (f ⟨y, hyB⟩).isLt; omega
          · rw [dif_neg hyB] at heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
    · rw [if_neg hxA] at heq
      by_cases hyA : y ∈ A
      · rw [if_pos hyA] at heq
        by_cases hxB' : x ∈ B'
        · rw [if_pos hxB'] at heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
        · rw [if_neg hxB'] at heq
          by_cases hxB : x ∈ B
          · rw [dif_pos hxB] at heq; have hv := congrArg Fin.val heq; dsimp at hv
            have := (f ⟨x, hxB⟩).isLt; omega
          · rw [dif_neg hxB] at heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
      · rw [if_neg hyA] at heq
        by_cases hxB' : x ∈ B'
        · rw [if_pos hxB'] at heq
          by_cases hyB' : y ∈ B'
          · exact hB'i x hxB' y hyB' hxy
          · rw [if_neg hyB'] at heq
            by_cases hyB : y ∈ B
            · rw [dif_pos hyB] at heq; have hv := congrArg Fin.val heq; dsimp at hv
              have := (f ⟨y, hyB⟩).isLt; omega
            · rw [dif_neg hyB] at heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
        · rw [if_neg hxB'] at heq
          by_cases hyB' : y ∈ B'
          · rw [if_pos hyB'] at heq
            by_cases hxB : x ∈ B
            · rw [dif_pos hxB] at heq; have hv := congrArg Fin.val heq; dsimp at hv
              have := (f ⟨x, hxB⟩).isLt; omega
            · rw [dif_neg hxB] at heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
          · rw [if_neg hyB'] at heq
            by_cases hxB : x ∈ B
            · by_cases hyB : y ∈ B
              · rw [dif_pos hxB, dif_pos hyB] at heq
                exact f.valid (show (G.induce _).Adj ⟨x, hxB⟩ ⟨y, hyB⟩ from hxy)
                  (Fin.ext (Fin.mk.inj heq))
              · have hyu := hmem_case y hyA hyB' hyB
                rcases hnu_not_B y hyu x hxy.symm with h | h
                · exact hxA h
                · exact hxB' h
            · have hxu := hmem_case x hxA hxB' hxB
              rcases hnu_not_B x hxu y hxy with h | h
              · exact hyA h
              · exact hyB' h
  have hcol_B := K4_free_colorable_bound G hK4 B
  have hgt : k - 3 < (B.card + 7) / 3 := by
    by_contra hle; exact hB_not (hcol_B.mono (by omega))
  change Nu.card + 3 * k - 12 ≤ n; omega


/-! ## Part 2 — Closed odd walks (verbatim from `File #77`) -/

/-- Helper: a closed walk of length `L` on `H` as a function `w : ℕ → Fin m` with `w 0 = w L`
and `∀ i < L, H.Adj (w i) (w (i + 1))`. -/
private def IsClosedWalk {m : ℕ} (H : SimpleGraph (Fin m)) (L : ℕ) (w : ℕ → Fin m) : Prop :=
  w 0 = w L ∧ ∀ i : ℕ, i < L → H.Adj (w i) (w (i + 1))

/-- Every non-bipartite finite graph contains a closed odd walk (via BFS/distance-parity `2`-coloring
on each connected component). -/
private lemma exists_closed_odd_walk_of_not_bipartite {m : ℕ} (H : SimpleGraph (Fin m))
    (hnot2 : ¬ H.Colorable 2) :
    ∃ L : ℕ, L % 2 = 1 ∧ ∃ w : ℕ → Fin m, IsClosedWalk H L w := by
  by_contra hno
  push Not at hno
  -- Show any two walks between the same vertices have the same length parity!
  have hwalk_concat : ∀ {L₁ L₂ : ℕ} {w₁ w₂ : ℕ → Fin m},
      (∀ i < L₁, H.Adj (w₁ i) (w₁ (i + 1))) →
      (∀ i < L₂, H.Adj (w₂ i) (w₂ (i + 1))) →
      w₁ L₁ = w₂ 0 →
      ∃ w : ℕ → Fin m, w 0 = w₁ 0 ∧ w (L₁ + L₂) = w₂ L₂ ∧
        ∀ i < L₁ + L₂, H.Adj (w i) (w (i + 1)) := by
    intro L₁ L₂ w₁ w₂ hw₁ hw₂ hjoin
    refine ⟨fun i => if i ≤ L₁ then w₁ i else w₂ (i - L₁), ?_, ?_, ?_⟩
    · simp
    · by_cases hL2 : L₂ = 0
      · subst hL2; simp [hjoin]
      · have hgt : ¬ (L₁ + L₂ ≤ L₁) := by omega
        simp [hgt]
    · intro i hi
      by_cases hi1 : i + 1 ≤ L₁
      · have hi0 : i ≤ L₁ := by omega
        simp only [if_pos hi0, if_pos hi1]
        exact hw₁ i (by omega)
      · by_cases hi0 : i ≤ L₁
        · have hi_eq : i = L₁ := by omega
          rw [hi_eq]
          simp only [if_pos (le_refl L₁), if_neg (by omega : ¬ (L₁ + 1 ≤ L₁)), hjoin]
          have : L₁ + 1 - L₁ = 1 := by omega
          rw [this]
          exact hw₂ 0 (by omega)
        · simp only [if_neg hi0, if_neg hi1]
          have hsub : i + 1 - L₁ = (i - L₁) + 1 := by omega
          rw [hsub]
          exact hw₂ (i - L₁) (by omega)
  have hwalk_rev : ∀ {L : ℕ} {w : ℕ → Fin m},
      (∀ i < L, H.Adj (w i) (w (i + 1))) →
      ∃ w' : ℕ → Fin m, w' 0 = w L ∧ w' L = w 0 ∧
        ∀ i < L, H.Adj (w' i) (w' (i + 1)) := by
    intro L w hw
    refine ⟨fun i => w (L - i), by simp, by simp, fun i hi => ?_⟩
    dsimp only
    have h1 : L - i = (L - (i + 1)) + 1 := by omega
    rw [h1]
    exact (hw (L - (i + 1)) (by omega)).symm
  -- No two walks between `a` and `b` can have opposite parity:
  have hsame_parity : ∀ {a b : Fin m} {L₁ L₂ : ℕ} {w₁ w₂ : ℕ → Fin m},
      w₁ 0 = a → w₁ L₁ = b → (∀ i < L₁, H.Adj (w₁ i) (w₁ (i + 1))) →
      w₂ 0 = a → w₂ L₂ = b → (∀ i < L₂, H.Adj (w₂ i) (w₂ (i + 1))) →
      L₁ % 2 = L₂ % 2 := by
    intro a b L₁ L₂ w₁ w₂ h10 h1L hw1 h20 h2L hw2
    by_contra hne
    obtain ⟨w2r, h2r0, h2rL, hw2r⟩ := hwalk_rev hw2
    obtain ⟨wc, hc0, hcL, hwc⟩ := hwalk_concat hw1 hw2r (h1L.trans (h2L.symm.trans h2r0.symm))
    have hodd : (L₁ + L₂) % 2 = 1 := by omega
    exact hno (L₁ + L₂) hodd wc ⟨hc0.trans (h10.trans (h20.symm.trans (h2rL.symm.trans hcL.symm))), hwc⟩
  -- Pick a canonical representative in each component (`Finset.min'` of reachable vertices)
  let Reach (a b : Fin m) : Prop :=
    ∃ L : ℕ, ∃ w : ℕ → Fin m, w 0 = a ∧ w L = b ∧ ∀ i < L, H.Adj (w i) (w (i + 1))
  have hReach_refl : ∀ a : Fin m, Reach a a := fun a => ⟨0, fun _ => a, rfl, rfl, fun _ h => by omega⟩
  have hReach_symm : ∀ {a b : Fin m}, Reach a b → Reach b a := by
    rintro a b ⟨L, w, h0, hL, hw⟩
    obtain ⟨w', h0', hL', hw'⟩ := hwalk_rev hw
    exact ⟨L, w', h0'.trans hL, hL'.trans h0, hw'⟩
  have hReach_trans : ∀ {a b c : Fin m}, Reach a b → Reach b c → Reach a c := by
    rintro a b c ⟨L₁, w₁, h10, h1L, hw1⟩ ⟨L₂, w₂, h20, h2L, hw2⟩
    obtain ⟨wc, hc0, hcL, hwc⟩ := hwalk_concat hw1 hw2 (h1L.trans h20.symm)
    exact ⟨L₁ + L₂, wc, hc0.trans h10, hcL.trans h2L, hwc⟩
  let comp (v : Fin m) : Finset (Fin m) := Finset.univ.filter (fun u => Reach v u)
  have hcomp_ne : ∀ v : Fin m, (comp v).Nonempty := fun v =>
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hReach_refl v⟩⟩
  let rep (v : Fin m) : Fin m := (comp v).min' (hcomp_ne v)
  have hrep_reach : ∀ v : Fin m, Reach (rep v) v := fun v =>
    hReach_symm (Finset.mem_filter.mp (Finset.min'_mem (comp v) (hcomp_ne v))).2
  have hrep_adj : ∀ {u v : Fin m}, H.Adj u v → rep u = rep v := by
    intro u v huv
    have hruv : Reach u v := ⟨1, fun i => if i = 0 then u else v, rfl, rfl, fun i hi => by
      have : i = 0 := by omega
      subst this; simpa using huv⟩
    have hcomp_eq : comp u = comp v := by
      ext z; simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => hReach_trans (hReach_symm hruv) h, fun h => hReach_trans hruv h⟩
    simp only [rep, hcomp_eq]
  -- Color each vertex by parity of walk length from `rep v` to `v`!
  let colFun : Fin m → Fin 2 := fun v =>
    ⟨(Classical.choose (hrep_reach v)) % 2, Nat.mod_lt _ (by omega)⟩
  apply hnot2
  refine ⟨Coloring.mk colFun ?_⟩
  intro u v huv hcol
  have hru := Classical.choose_spec (hrep_reach u)
  obtain ⟨wu, hwu0, hwuL, hwu⟩ := hru
  have hrv := Classical.choose_spec (hrep_reach v)
  obtain ⟨wv, hwv0, hwvL, hwv⟩ := hrv
  -- Extend `wu` by edge `uv` to get a walk from `rep u = rep v` to `v` of length `Lu + 1`!
  have hstep : ∃ w1 : ℕ → Fin m, w1 0 = u ∧ w1 1 = v ∧ ∀ i < 1, H.Adj (w1 i) (w1 (i + 1)) :=
    ⟨fun i => if i = 0 then u else v, rfl, rfl, fun i hi => by
      have : i = 0 := by omega
      subst this; simpa using huv⟩
  obtain ⟨w1, hw10, hw11, hw1⟩ := hstep
  obtain ⟨wuv, hwuv0, hwuvL, hwuv⟩ := hwalk_concat hwu hw1 (hwuL.trans hw10.symm)
  have hpar := hsame_parity (hwuv0.trans (hwu0.trans (hrep_adj huv))) (hwuvL.trans hw11) hwuv
    hwv0 hwvL hwv
  have hval := congrArg Fin.val hcol
  dsimp only [colFun] at hval
  omega


/-! ## Part 3 — Andrásfai odd-girth dichotomy (`C_5` or `7d ≤ 2|S|`) -/

/-- A graph is triangle-free if no three vertices are mutually adjacent. -/
def TriangleFree {m : ℕ} (H : SimpleGraph (Fin m)) : Prop :=
  ∀ a b c : Fin m, H.Adj a b → H.Adj b c → ¬ H.Adj a c

/-- **Odd-girth dichotomy (Andrásfai, `r = 3`)**: a triangle-free non-bipartite graph `H` on `Fin n`
whose edges all start in `S`, with every vertex of `S` of `H`-degree `≥ d`, either has a closed
`5`-walk or satisfies **`7 * d ≤ 2 * |S|`**. -/
theorem andrasfai_C5_or_7d_le {n d : ℕ} (H : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hS : ∀ x y : Fin n, H.Adj x y → x ∈ S)
    (htf : TriangleFree H) (hnot2 : ¬ H.Colorable 2)
    (hdeg : ∀ v ∈ S, d ≤ (Finset.univ.filter (fun u : Fin n => H.Adj v u)).card) :
    7 * d ≤ 2 * S.card ∨ ∃ c : Fin 5 → Fin n, ∀ i : Fin 5, H.Adj (c i) (c (i + 1)) := by
  by_cases hC5 : ∃ c : Fin 5 → Fin n, ∀ i : Fin 5, H.Adj (c i) (c (i + 1))
  · exact Or.inr hC5
  left
  have hex : ∃ L : ℕ, L % 2 = 1 ∧ ∃ w : ℕ → Fin n, IsClosedWalk H L w :=
    exists_closed_odd_walk_of_not_bipartite H hnot2
  let L := Nat.find (p := fun L => L % 2 = 1 ∧ ∃ w : ℕ → Fin n, IsClosedWalk H L w) hex
  have hL_spec := Nat.find_spec (p := fun L => L % 2 = 1 ∧ ∃ w : ℕ → Fin n, IsClosedWalk H L w) hex
  have hL_min : ∀ L' < L, ¬ (L' % 2 = 1 ∧ ∃ w : ℕ → Fin n, IsClosedWalk H L' w) :=
    fun L' hlt => Nat.find_min (p := fun L => L % 2 = 1 ∧ ∃ w : ℕ → Fin n, IsClosedWalk H L w) hex hlt
  obtain ⟨hL_odd, w, hw0L, hw_adj⟩ := hL_spec
  change L % 2 = 1 at hL_odd
  change w 0 = w L at hw0L
  change ∀ i : ℕ, i < L → H.Adj (w i) (w (i + 1)) at hw_adj
  -- Step 1: `L ≥ 7` (not `1` by looplessness, not `3` by triangle-freeness, not `5` since there is no closed `5`-walk!)
  have hL_ge7 : 7 ≤ L := by
    by_contra hlt
    have h135 : L = 1 ∨ L = 3 ∨ L = 5 := by omega
    rcases h135 with h1 | h3 | h5
    · have h01 := hw_adj 0 (by omega)
      rw [h1] at hw0L
      exact h01.ne hw0L
    · have h01 := hw_adj 0 (by omega)
      have h12 := hw_adj 1 (by omega)
      have h23 := hw_adj 2 (by omega)
      rw [h3] at hw0L
      rw [← hw0L] at h23
      exact htf (w 0) (w 1) (w 2) h01 h12 h23.symm
    · apply hC5
      refine ⟨fun i => w i.val, fun i => ?_⟩
      have hval : ∀ i : Fin 5, (i + 1).val = if i.val = 4 then 0 else i.val + 1 := by decide
      show H.Adj (w i.val) (w (i + 1).val)
      rw [hval i]
      split_ifs with h4
      · rw [h4]
        have hw50 : w 5 = w 0 := by rw [← h5]; exact hw0L.symm
        have h45 : H.Adj (w 4) (w 5) := hw_adj 4 (by omega)
        rwa [hw50] at h45
      · have hi := i.isLt
        exact hw_adj i.val (by omega)
  have hL_ge5 : 5 ≤ L := by omega
  -- Periodic extension `wp i = w (i % L)` satisfies `∀ i, H.Adj (wp i) (wp (i + 1))`!
  let wp : ℕ → Fin n := fun i => w (i % L)
  have hwp_adj : ∀ i : ℕ, H.Adj (wp i) (wp (i + 1)) := by
    intro i
    dsimp only [wp]
    by_cases hlast : i % L + 1 = L
    · have hmod : (i + 1) % L = 0 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L), hlast, Nat.mod_self]
      rw [hmod, hw0L]
      have h := hw_adj (i % L) (Nat.mod_lt i (by omega))
      rwa [hlast] at h
    · have hmod : (i + 1) % L = i % L + 1 := by
        have hlt : i % L + 1 < L := by
          have := Nat.mod_lt i (by omega : 0 < L); omega
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt hlt]
      rw [hmod]
      exact hw_adj (i % L) (Nat.mod_lt i (by omega))
  -- Any odd-length arc of length `d` (`d % 2 = 1`, `d + 2 < L`) between two neighbors of `x` gives a shorter closed odd walk!
  have hno_short_odd_arc : ∀ (x : Fin n) (s d : ℕ),
      H.Adj x (wp s) → H.Adj x (wp (s + d)) → d % 2 = 1 → d + 2 < L → False := by
    intro x s d hxs hxd hodd hshort
    let K := d + 2
    have hK_def : K = d + 2 := rfl
    apply hL_min K hshort
    refine ⟨by omega, fun t =>
      if t = 0 then x
      else if t ≤ K - 1 then wp (s + (t - 1))
      else x, ?_, ?_⟩
    · have hK0 : K ≠ 0 := by omega
      have hK1 : ¬ (K ≤ K - 1) := by omega
      simp [hK0, hK1]
    · intro t ht
      by_cases ht0 : t = 0
      · subst ht0
        have h1le : 1 ≤ K - 1 := by omega
        simp only [if_true, Nat.zero_add, Nat.one_ne_zero, if_false, if_pos h1le, Nat.sub_self, Nat.add_zero]
        exact hxs
      · by_cases ht_last : t + 1 = K
        · have ht_le : t ≤ K - 1 := by omega
          have hnot : ¬ (t + 1 ≤ K - 1) := by omega
          simp only [if_neg ht0, if_pos ht_le, if_neg (by omega : t + 1 ≠ 0), if_neg hnot]
          have hidx : s + (t - 1) = s + d := by omega
          rw [hidx]; exact hxd.symm
        · have ht_le : t ≤ K - 1 := by omega
          have ht1_le : t + 1 ≤ K - 1 := by omega
          simp only [if_neg ht0, if_pos ht_le, if_neg (by omega : t + 1 ≠ 0), if_pos ht1_le]
          have hidx : s + (t + 1 - 1) = (s + (t - 1)) + 1 := by omega
          rw [hidx]; exact hwp_adj (s + (t - 1))
  -- Step 3: EVERY vertex `x : Fin n` has AT MOST 2 neighbors among `{w i | i : Fin L}`!
  have hnbr_le2 : ∀ x : Fin n, (Finset.univ.filter (fun i : Fin L => H.Adj x (w i.val))).card ≤ 2 := by
    intro x
    by_contra hgt
    have hge3 : 3 ≤ (Finset.univ.filter (fun i : Fin L => H.Adj x (w i.val))).card := by omega
    obtain ⟨S3, hS3_sub, hS3_card⟩ := Finset.exists_subset_card_eq hge3
    obtain ⟨p, q, r, hpq, hpr, hqr, hS3_eq⟩ := Finset.card_eq_three.mp hS3_card
    have hx_of : ∀ i ∈ S3, H.Adj x (w i.val) := fun i hi => (Finset.mem_filter.mp (hS3_sub hi)).2
    have hxp : H.Adj x (w p.val) := hx_of p (by rw [hS3_eq]; simp)
    have hxq : H.Adj x (w q.val) := hx_of q (by rw [hS3_eq]; simp)
    have hxr : H.Adj x (w r.val) := hx_of r (by rw [hS3_eq]; simp)
    -- Helper: given three sorted indices `a < b < c < L` all adjacent to `x`, derive `False`!
    have hsorted : ∀ (a b c : ℕ), a < b → b < c → c < L →
        H.Adj x (w a) → H.Adj x (w b) → H.Adj x (w c) → False := by
      intro a b c hab hbc hcL hxa hxb hxc
      have hwpa : wp a = w a := by dsimp only [wp]; rw [Nat.mod_eq_of_lt (by omega)]
      have hwpb : wp b = w b := by dsimp only [wp]; rw [Nat.mod_eq_of_lt (by omega)]
      have hwpc : wp c = w c := by dsimp only [wp]; rw [Nat.mod_eq_of_lt hcL]
      have hwp_wrap : wp (c + (L - (c - a))) = w a := by
        dsimp only [wp]
        have h1 : (c + (L - (c - a))) % L = (a + L) % L := by congr 1; omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      -- No two adjacent on the cycle (triangle-free!):
      have hne_ab : b - a ≠ 1 := by
        intro h1
        have hwa : H.Adj (w a) (w b) := by
          have : b = a + 1 := by omega
          rw [this]; exact hw_adj a (by omega)
        exact htf x (w a) (w b) hxa hwa hxb
      have hne_bc : c - b ≠ 1 := by
        intro h1
        have hwb : H.Adj (w b) (w c) := by
          have : c = b + 1 := by omega
          rw [this]; exact hw_adj b (by omega)
        exact htf x (w b) (w c) hxb hwb hxc
      have hne_ca : L - (c - a) ≠ 1 := by
        intro h1
        have ha0 : a = 0 := by omega
        have hcL1 : c = L - 1 := by omega
        have hwc : H.Adj (w c) (w a) := by
          have h := hw_adj (L - 1) (by omega)
          have hL1 : L - 1 + 1 = L := by omega
          rw [hL1, ← hw0L] at h
          rw [ha0, hcL1]; exact h
        exact htf x (w c) (w a) hxc hwc hxa
      -- The 3 arcs `d1 = b - a ≥ 2`, `d2 = c - b ≥ 2`, `d3 = L - (c - a) ≥ 2` sum to `L` (odd)!
      -- At least one of `d1, d2, d3` is ODD, and since the other two sum to ≥ 4, it has `d + 2 < L`!
      by_cases hd1 : (b - a) % 2 = 1
      · exact hno_short_odd_arc x a (b - a) (hwpa.symm ▸ hxa)
          (by rw [Nat.add_sub_cancel' (le_of_lt hab), hwpb]; exact hxb) hd1 (by omega)
      · by_cases hd2 : (c - b) % 2 = 1
        · exact hno_short_odd_arc x b (c - b) (hwpb.symm ▸ hxb)
            (by rw [Nat.add_sub_cancel' (le_of_lt hbc), hwpc]; exact hxc) hd2 (by omega)
        · exact hno_short_odd_arc x c (L - (c - a)) (hwpc.symm ▸ hxc)
            (hwp_wrap.symm ▸ hxa) (by omega) (by omega)
    -- Sort `p.val, q.val, r.val` (all pairwise distinct since `p, q, r : Fin L` are distinct):
    have hpq' : p.val ≠ q.val := fun h => hpq (Fin.ext h)
    have hpr' : p.val ≠ r.val := fun h => hpr (Fin.ext h)
    have hqr' : q.val ≠ r.val := fun h => hqr (Fin.ext h)
    rcases lt_or_gt_of_ne hpq' with hpq_lt | hqp_lt
    · rcases lt_or_gt_of_ne hqr' with hqr_lt | hrq_lt
      · exact hsorted p.val q.val r.val hpq_lt hqr_lt r.isLt hxp hxq hxr
      · rcases lt_or_gt_of_ne hpr' with hpr_lt | hrp_lt
        · exact hsorted p.val r.val q.val hpr_lt hrq_lt q.isLt hxp hxr hxq
        · exact hsorted r.val p.val q.val hrp_lt hpq_lt q.isLt hxr hxp hxq
    · rcases lt_or_gt_of_ne hpr' with hpr_lt | hrp_lt
      · exact hsorted q.val p.val r.val hqp_lt hpr_lt r.isLt hxq hxp hxr
      · rcases lt_or_gt_of_ne hqr' with hqr_lt | hrq_lt
        · exact hsorted q.val r.val p.val hqr_lt hrp_lt p.isLt hxq hxr hxp
        · exact hsorted r.val q.val p.val hrq_lt hqp_lt p.isLt hxr hxq hxp
  -- Step 4: Double-count edges between `{w i | i : Fin L}` and `Fin n`!
  -- `L * d ≤ ∑ i : Fin L, deg(w i) = ∑ x : Fin n, |{i : Fin L | H.Adj x (w i)}| ≤ 2 * m`!
  have hsum_eq : ∑ i : Fin L, (Finset.univ.filter (fun x : Fin n => H.Adj (w i.val) x)).card =
      ∑ x : Fin n, (Finset.univ.filter (fun i : Fin L => H.Adj x (w i.val))).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases h : H.Adj (w i.val) x
    · simp [h, h.symm]
    · have h' : ¬ H.Adj x (w i.val) := fun h2 => h h2.symm
      simp [h, h']
  have hlo : L * d ≤ ∑ i : Fin L, (Finset.univ.filter (fun x : Fin n => H.Adj (w i.val) x)).card := by
    calc L * d = ∑ _i : Fin L, d := by simp
      _ ≤ ∑ i : Fin L, (Finset.univ.filter (fun x : Fin n => H.Adj (w i.val) x)).card :=
        Finset.sum_le_sum fun i _ => hdeg (w i.val) (hS _ _ (hw_adj i.val i.isLt))
  have hzero : ∀ x ∈ (Finset.univ : Finset (Fin n)), x ∉ S →
      (Finset.univ.filter (fun i : Fin L => H.Adj x (w i.val))).card = 0 := by
    intro x _ hx
    exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun i _ h => hx (hS _ _ h)))
  have hhi : ∑ x : Fin n, (Finset.univ.filter (fun i : Fin L => H.Adj x (w i.val))).card ≤ 2 * S.card := by
    calc ∑ x : Fin n, (Finset.univ.filter (fun i : Fin L => H.Adj x (w i.val))).card
        = ∑ x ∈ S, (Finset.univ.filter (fun i : Fin L => H.Adj x (w i.val))).card :=
          (Finset.sum_subset (Finset.subset_univ S) hzero).symm
      _ ≤ ∑ _x ∈ S, 2 := Finset.sum_le_sum fun x _ => hnbr_le2 x
      _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have h7d_le_Ld : 7 * d ≤ L * d := Nat.mul_le_mul_right d hL_ge7
  omega



/-! ## Part 4 — `C_5`-clone colouring -/

/-- `v` is a **`C_5`-clone** of some position `i` of `c`: adjacent to `c (i + 4)` and `c (i + 1)`. -/
def IsClone {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin 5 → Fin n) (v : Fin n) : Prop :=
  ∃ i : Fin 5, G.Adj v (c (i + 4)) ∧ G.Adj v (c (i + 1))

/-- Colour of position `i` in the proper `3`-colouring `0, 1, 0, 1, 2` of `C_5`. -/
def col5 (i : Fin 5) : ℕ := if i.val = 4 then 2 else i.val % 2

lemma col5_lt (i : Fin 5) : col5 i < 3 := by
  unfold col5; split_ifs <;> omega

lemma col5_eq : ∀ i j : Fin 5, col5 i = col5 j → (j = i ∨ j = i + 2 ∨ j = i + 3) := by
  unfold col5; decide

lemma fin5_add_two_four : ∀ i : Fin 5, i + 2 + 4 = i + 1 := by decide

lemma fin5_add_three_one : ∀ i : Fin 5, i + 3 + 1 = i + 4 := by decide

lemma fin5_three_consec : ∀ a b d : Fin 5, a ≠ b → a ≠ d → b ≠ d →
    (b = a + 1 ∨ a = b + 1 ∨ d = a + 1 ∨ a = d + 1 ∨ d = b + 1 ∨ b = d + 1) := by decide

lemma fin5_two_clone : ∀ a b : Fin 5, a ≠ b → b ≠ a + 1 → a ≠ b + 1 →
    ∃ i : Fin 5, (a = i + 4 ∧ b = i + 1) ∨ (b = i + 4 ∧ a = i + 1) := by decide

/-- In a `K_4`-free graph, a neighbour `v` of `u` sees at most `2` positions of a `5`-walk `c`
inside `N(u)`, and at most `1` unless `v` is a `C_5`-clone. -/
lemma clone_nbr_count {n : ℕ} (G : SimpleGraph (Fin n))
    (hK4 : ∀ a b c d : Fin n, G.Adj a b → G.Adj a c → G.Adj a d →
      G.Adj b c → G.Adj b d → ¬ G.Adj c d)
    (u : Fin n) (c : Fin 5 → Fin n) (hcN : ∀ i, G.Adj u (c i))
    (hc : ∀ i : Fin 5, G.Adj (c i) (c (i + 1))) (v : Fin n) (huv : G.Adj u v) :
    (Finset.univ.filter (fun i : Fin 5 => G.Adj v (c i))).card ≤
      (if IsClone G c v then 2 else 1) := by
  have hno : ∀ i : Fin 5, G.Adj v (c i) → ¬ G.Adj v (c (i + 1)) := fun i h1 h2 =>
    hK4 u v (c i) (c (i + 1)) huv (hcN i) (hcN (i + 1)) h1 h2 (hc i)
  have hmemT : ∀ i, i ∈ Finset.univ.filter (fun i : Fin 5 => G.Adj v (c i)) ↔ G.Adj v (c i) :=
    fun i => by simp
  have hle2 : (Finset.univ.filter (fun i : Fin 5 => G.Adj v (c i))).card ≤ 2 := by
    by_contra h3
    obtain ⟨S3, hS3T, hS3c⟩ := Finset.exists_subset_card_eq
      (show 3 ≤ (Finset.univ.filter (fun i : Fin 5 => G.Adj v (c i))).card by omega)
    obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := Finset.card_eq_three.mp hS3c
    have ha := (hmemT a).mp (hS3T (by simp))
    have hb := (hmemT b).mp (hS3T (by simp))
    have hd := (hmemT d).mp (hS3T (by simp))
    rcases fin5_three_consec a b d hab had hbd with h | h | h | h | h | h
    · exact hno a ha (by rw [← h]; exact hb)
    · exact hno b hb (by rw [← h]; exact ha)
    · exact hno a ha (by rw [← h]; exact hd)
    · exact hno d hd (by rw [← h]; exact ha)
    · exact hno b hb (by rw [← h]; exact hd)
    · exact hno d hd (by rw [← h]; exact hb)
  split_ifs with hcl
  · exact hle2
  · by_contra h2
    obtain ⟨S2, hS2T, hS2c⟩ := Finset.exists_subset_card_eq
      (show 2 ≤ (Finset.univ.filter (fun i : Fin 5 => G.Adj v (c i))).card by omega)
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS2c
    have ha := (hmemT a).mp (hS2T (by simp))
    have hb := (hmemT b).mp (hS2T (by simp))
    have hb1 : b ≠ a + 1 := fun h => hno a ha (by rw [← h]; exact hb)
    have ha1 : a ≠ b + 1 := fun h => hno b hb (by rw [← h]; exact ha)
    obtain ⟨i, hi | hi⟩ := fin5_two_clone a b hab hb1 ha1
    · exact hcl ⟨i, by rw [← hi.1]; exact ha, by rw [← hi.2]; exact hb⟩
    · exact hcl ⟨i, by rw [← hi.1]; exact hb, by rw [← hi.2]; exact ha⟩

/-- **Clone double count**: `∑ᵢ |N(c i) ∩ N(u)| ≤ |W| + |N(u)|` where `W` = clones in `N(u)`. -/
lemma clone_sum_le {n : ℕ} (G : SimpleGraph (Fin n))
    (hK4 : ∀ a b c d : Fin n, G.Adj a b → G.Adj a c → G.Adj a d →
      G.Adj b c → G.Adj b d → ¬ G.Adj c d)
    (u : Fin n) (c : Fin 5 → Fin n) (hcN : ∀ i, G.Adj u (c i))
    (hc : ∀ i : Fin 5, G.Adj (c i) (c (i + 1))) :
    ∑ i : Fin 5, ((Finset.univ.filter (G.Adj u)).filter (G.Adj (c i))).card ≤
      ((Finset.univ.filter (G.Adj u)).filter (IsClone G c)).card +
        (Finset.univ.filter (G.Adj u)).card := by
  generalize hNu : Finset.univ.filter (G.Adj u) = Nu
  have hswap : ∑ i : Fin 5, (Nu.filter (G.Adj (c i))).card =
      ∑ v ∈ Nu, (Finset.univ.filter (fun i : Fin 5 => G.Adj v (c i))).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases h : G.Adj (c i) v
    · simp [h, h.symm]
    · have h' : ¬ G.Adj v (c i) := fun h2 => h h2.symm
      simp [h, h']
  have hpt : ∀ v ∈ Nu, (Finset.univ.filter (fun i : Fin 5 => G.Adj v (c i))).card ≤
      1 + (if IsClone G c v then 1 else 0) := fun v hv => by
    have huv : G.Adj u v := by rw [← hNu] at hv; exact (Finset.mem_filter.mp hv).2
    have h := clone_nbr_count G hK4 u c hcN hc v huv
    split_ifs at h ⊢ <;> omega
  calc ∑ i : Fin 5, (Nu.filter (G.Adj (c i))).card
      = ∑ v ∈ Nu, (Finset.univ.filter (fun i : Fin 5 => G.Adj v (c i))).card := hswap
    _ ≤ ∑ v ∈ Nu, (1 + (if IsClone G c v then 1 else 0)) := Finset.sum_le_sum hpt
    _ = (Nu.filter (IsClone G c)).card + Nu.card := by
      rw [Finset.sum_add_distrib, Finset.card_filter, Finset.card_eq_sum_ones Nu]; ring

/-- **Clone colouring**: if `G` is not `(k - 1)`-colourable then `G - W` is not `(k - 4)`-colourable,
where `W` is the set of `C_5`-clones in `N(u)` (properly `3`-coloured by `col5`). -/
lemma clone_complement_not_colorable {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hK4 : ∀ a b c d : Fin n, G.Adj a b → G.Adj a c → G.Adj a d →
      G.Adj b c → G.Adj b d → ¬ G.Adj c d)
    (hnot : ¬ G.Colorable (k - 1)) (u : Fin n) (c : Fin 5 → Fin n)
    (hcN : ∀ i, G.Adj u (c i)) :
    ¬ (G.induce ((Finset.univ \ (Finset.univ.filter (G.Adj u)).filter (IsClone G c) :
      Finset (Fin n)) : Set (Fin n))).Colorable (k - 4) := by
  generalize hW : (Finset.univ.filter (G.Adj u)).filter (IsClone G c) = W
  rintro ⟨f⟩
  have hWu : ∀ x ∈ W, G.Adj u x := fun x hx => by
    rw [← hW] at hx; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
  have hWcl : ∀ x ∈ W, IsClone G c x := fun x hx => by
    rw [← hW] at hx; exact (Finset.mem_filter.mp hx).2
  obtain ⟨typ, htyp⟩ : ∃ typ : Fin n → Fin 5, ∀ x ∈ W,
      G.Adj x (c (typ x + 4)) ∧ G.Adj x (c (typ x + 1)) :=
    ⟨fun x => if h : IsClone G c x then Classical.choose h else 0, fun x hx => by
      have h := hWcl x hx
      simp only [dif_pos h]
      exact Classical.choose_spec h⟩
  have hmemT : ∀ x, x ∉ W → x ∈ ((Finset.univ \ W : Finset (Fin n)) : Set (Fin n)) :=
    fun x hx => by simp [hx]
  obtain ⟨g, hg_lt, hg_valid⟩ : ∃ g : Fin n → ℕ, (∀ x, x ∉ W → g x < k - 4) ∧
      (∀ x y, x ∉ W → y ∉ W → G.Adj x y → g x ≠ g y) := by
    refine ⟨fun x => if hx : x ∉ W then (f ⟨x, hmemT x hx⟩).val else 0,
      fun x hx => ?_, fun x y hx hy hxy => ?_⟩
    · simp only [dif_pos hx]; exact (f _).isLt
    · simp only [dif_pos hx, dif_pos hy]
      intro hval
      exact f.valid (show (G.induce _).Adj ⟨x, hmemT x hx⟩ ⟨y, hmemT y hy⟩ from hxy) (Fin.ext hval)
  apply hnot
  refine ⟨Coloring.mk (fun x => ⟨if x ∈ W then k - 4 + col5 (typ x) else g x, ?_⟩) ?_⟩
  · split_ifs with hx
    · have := col5_lt (typ x); omega
    · have := hg_lt x hx; omega
  · intro x y hxy heq
    have hv := congrArg Fin.val heq
    dsimp only at hv
    by_cases hx : x ∈ W <;> by_cases hy : y ∈ W
    · rw [if_pos hx, if_pos hy] at hv
      have hcol : col5 (typ x) = col5 (typ y) := by omega
      have hux := hWu x hx
      have huy := hWu y hy
      obtain ⟨hx4, hx1⟩ := htyp x hx
      obtain ⟨hy4, hy1⟩ := htyp y hy
      rcases col5_eq (typ x) (typ y) hcol with h | h | h
      · rw [h] at hy1
        exact hK4 u x y (c (typ x + 1)) hux huy (hcN _) hxy hx1 hy1
      · rw [h, fin5_add_two_four] at hy4
        exact hK4 u x y (c (typ x + 1)) hux huy (hcN _) hxy hx1 hy4
      · rw [h, fin5_add_three_one] at hy1
        exact hK4 u x y (c (typ x + 4)) hux huy (hcN _) hxy hx4 hy1
    · rw [if_pos hx, if_neg hy] at hv
      have := hg_lt y hy; omega
    · rw [if_neg hx, if_pos hy] at hv
      have := hg_lt x hx; omega
    · rw [if_neg hx, if_neg hy] at hv
      exact hg_valid x y hx hy hxy hv

/-! ## Part 5 — Main three-way order theorem and corollaries -/

/-- **Main Theorem (`dc_K4_free_order_three_way`)** (all `k ≥ 4`, all `n ∈ ℕ`):
for every `K_4`-free `G` with `¬ G.Colorable (k - 1)` and every vertex `u` of minimum degree `δ`:
**`12δ ≤ 7n ∨ 9δ + 3k ≤ 6n + 16 ∨ δ + 3k ≤ n + 12`**. -/
theorem dc_K4_free_order_three_way {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hK4 : ∀ a b c d : Fin n, G.Adj a b → G.Adj a c → G.Adj a d →
      G.Adj b c → G.Adj b d → ¬ G.Adj c d)
    (hnot : ¬ G.Colorable (k - 1)) (u : Fin n)
    (hmin : ∀ x : Fin n, (Finset.univ.filter (G.Adj u)).card ≤ (Finset.univ.filter (G.Adj x)).card) :
    12 * (Finset.univ.filter (G.Adj u)).card ≤ 7 * n ∨
      9 * (Finset.univ.filter (G.Adj u)).card + 3 * k ≤ 6 * n + 16 ∨
      (Finset.univ.filter (G.Adj u)).card + 3 * k ≤ n + 12 := by
  have hbip := dc_K4_free_bipartite_Nu_order_ge hk G hK4 hnot u
  have hclone_sum := clone_sum_le G hK4 u
  have hclone_col := clone_complement_not_colorable hk G hK4 hnot u
  generalize hNu : Finset.univ.filter (G.Adj u) = Nu at hmin hbip hclone_sum hclone_col ⊢
  have hmemNu : ∀ x, x ∈ Nu ↔ G.Adj u x := fun x => by rw [← hNu]; simp
  have hnu : u ∉ Nu := fun h => G.loopless.irrefl u ((hmemNu u).mp h)
  obtain ⟨B, hB⟩ : ∃ B : Finset (Fin n), B = Finset.univ \ insert u Nu := ⟨_, rfl⟩
  have hpart : Nu.card + B.card + 1 = n := by
    have h1 := Finset.card_sdiff_of_subset (Finset.subset_univ (insert u Nu))
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem hnu] at h1
    have hle : Nu.card + 1 ≤ n := by
      have := Finset.card_le_card (Finset.subset_univ (insert u Nu))
      rwa [Finset.card_insert_of_notMem hnu, Finset.card_univ, Fintype.card_fin] at this
    rw [hB]; omega
  have hd_Nu : ∀ v ∈ Nu, Nu.card - 1 - B.card ≤ (Nu.filter (G.Adj v)).card := fun v _ => by
    have hsub : Finset.univ.filter (G.Adj v) ⊆ insert u (Nu.filter (G.Adj v) ∪ B) := fun z hz => by
      have hvz := (Finset.mem_filter.mp hz).2
      by_cases hzu : z = u
      · exact Finset.mem_insert.mpr (Or.inl hzu)
      by_cases hzN : z ∈ Nu
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr
          (Or.inl (Finset.mem_filter.mpr ⟨hzN, hvz⟩))))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr (by
          rw [hB]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hzu, hzN]⟩))))
    have hle := (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ (Finset.card_union_le _ _)))
    have hmv : Nu.card ≤ (Finset.univ.filter (G.Adj v)).card := hmin v
    omega
  obtain ⟨H, hHadj⟩ : ∃ H : SimpleGraph (Fin n), ∀ x y, H.Adj x y ↔ G.Adj x y ∧ x ∈ Nu ∧ y ∈ Nu :=
    ⟨{ Adj := fun x y => G.Adj x y ∧ x ∈ Nu ∧ y ∈ Nu
       symm := ⟨fun x y h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
       loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }, fun _ _ => Iff.rfl⟩
  have htfH : TriangleFree H := fun a b c hab hbc hac => by
    rw [hHadj] at hab hbc hac
    exact hK4 u a b c ((hmemNu a).mp hab.2.1) ((hmemNu b).mp hbc.2.1) ((hmemNu c).mp hbc.2.2)
      hab.1 hac.1 hbc.1
  by_cases h2 : H.Colorable 2
  · -- Case 1: bipartite `N(u)`.
    obtain ⟨col⟩ := h2
    right; right
    have hcov : Nu.filter (fun x => (col x).val = 0) ∪ Nu.filter (fun x => (col x).val = 1) = Nu := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        have hlt := (col x).isLt
        have h01 : (col x).val = 0 ∨ (col x).val = 1 := by omega
        rcases h01 with h0 | h1
        · exact Or.inl ⟨h, h0⟩
        · exact Or.inr ⟨h, h1⟩
    have hind : ∀ j : ℕ, ∀ a₁ ∈ Nu.filter (fun x => (col x).val = j),
        ∀ a₂ ∈ Nu.filter (fun x => (col x).val = j), ¬ G.Adj a₁ a₂ := by
      intro j a₁ h₁ a₂ h₂ hadj
      rw [Finset.mem_filter] at h₁ h₂
      exact col.valid ((hHadj a₁ a₂).mpr ⟨hadj, h₁.1, h₂.1⟩) (Fin.ext (h₁.2.trans h₂.2.symm))
    have := hbip _ _ hcov (hind 0) (hind 1)
    omega
  · have hS : ∀ x y : Fin n, H.Adj x y → x ∈ Nu := fun x y h => ((hHadj x y).mp h).2.1
    rcases andrasfai_C5_or_7d_le H Nu hS htfH h2 (d := Nu.card - 1 - B.card) (fun v hv => by
        refine (hd_Nu v hv).trans (Finset.card_le_card fun z hz => ?_)
        rw [Finset.mem_filter] at hz ⊢
        exact ⟨Finset.mem_univ _, (hHadj v z).mpr ⟨hz.2, hv, hz.1⟩⟩) with h7 | ⟨c, hc⟩
    · -- Case 3: odd girth `≥ 7`.
      left; omega
    · -- Case 2: `C_5`-clones.
      right; left
      have hcN : ∀ i, G.Adj u (c i) := fun i => (hmemNu _).mp ((hHadj _ _).mp (hc i)).2.1
      have hcG : ∀ i : Fin 5, G.Adj (c i) (c (i + 1)) := fun i => ((hHadj _ _).mp (hc i)).1
      have hsum := hclone_sum c hcN hcG
      have hlo : 5 * (Nu.card - 1 - B.card) ≤ ∑ i : Fin 5, (Nu.filter (G.Adj (c i))).card := by
        calc 5 * (Nu.card - 1 - B.card) = ∑ _i : Fin 5, (Nu.card - 1 - B.card) := by simp
          _ ≤ ∑ i : Fin 5, (Nu.filter (G.Adj (c i))).card :=
            Finset.sum_le_sum fun i _ => hd_Nu (c i) ((hmemNu _).mpr (hcN i))
      have hnc := hclone_col c hcN
      have hcolT := K4_free_colorable_bound G hK4 (Finset.univ \ Nu.filter (IsClone G c))
      have hgt : k - 4 < ((Finset.univ \ Nu.filter (IsClone G c)).card + 7) / 3 := by
        by_contra hle
        exact hnc (hcolT.mono (by omega))
      have hTcard : (Finset.univ \ Nu.filter (IsClone G c)).card =
          n - (Nu.filter (IsClone G c)).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have hWle : (Nu.filter (IsClone G c)).card ≤ Nu.card := Finset.card_filter_le _ _
      omega

/-- **Corollary 1 (`dc_K4_free_all_k_ge8_24k_le_7n_add_14`)** (all `k ≥ 8`, all `n`): with
`δ ≥ 2k` (`File #78`), every `K_4`-free `k`-chromatic double-critical graph has **`24k ≤ 7n + 14`**
(`n ≥ 33` at `k = 10`, `n ≥ 40` at `k = 12`, `n ≥ 69` at `k = 20`, `n ≥ 341` at `k = 100`). -/
theorem dc_K4_free_all_k_ge8_24k_le_7n_add_14 {n k : ℕ} (hk : 8 ≤ k) (G : SimpleGraph (Fin n))
    (hK4 : ∀ a b c d : Fin n, G.Adj a b → G.Adj a c → G.Adj a d →
      G.Adj b c → G.Adj b d → ¬ G.Adj c d)
    (hnot : ¬ G.Colorable (k - 1)) (u : Fin n)
    (hmin : ∀ x : Fin n, (Finset.univ.filter (G.Adj u)).card ≤ (Finset.univ.filter (G.Adj x)).card)
    (hδ : 2 * k ≤ (Finset.univ.filter (G.Adj u)).card) :
    24 * k ≤ 7 * n + 14 := by
  rcases dc_K4_free_order_three_way (by omega) G hK4 hnot u hmin with h | h | h <;> omega

/-- **Corollary 2 (`dc_K4_free_all_k_ge38_24k_le_7n`)** (all `k ≥ 38`): **`24k ≤ 7n`**. -/
theorem dc_K4_free_all_k_ge38_24k_le_7n {n k : ℕ} (hk : 38 ≤ k) (G : SimpleGraph (Fin n))
    (hK4 : ∀ a b c d : Fin n, G.Adj a b → G.Adj a c → G.Adj a d →
      G.Adj b c → G.Adj b d → ¬ G.Adj c d)
    (hnot : ¬ G.Colorable (k - 1)) (u : Fin n)
    (hmin : ∀ x : Fin n, (Finset.univ.filter (G.Adj u)).card ≤ (Finset.univ.filter (G.Adj x)).card)
    (hδ : 2 * k ≤ (Finset.univ.filter (G.Adj u)).card) :
    24 * k ≤ 7 * n := by
  rcases dc_K4_free_order_three_way (by omega) G hK4 hnot u hmin with h | h | h <;> omega

/-- **Corollary 3 (`dc_K4_free_k10_order_ge_33`)**: `K_4`-free `10`-chromatic double-critical graphs
(`δ ≥ 20`) have **`n ≥ 33`** (previous: `32`). -/
theorem dc_K4_free_k10_order_ge_33 {n : ℕ} (G : SimpleGraph (Fin n))
    (hK4 : ∀ a b c d : Fin n, G.Adj a b → G.Adj a c → G.Adj a d →
      G.Adj b c → G.Adj b d → ¬ G.Adj c d)
    (hnot : ¬ G.Colorable 9) (u : Fin n)
    (hmin : ∀ x : Fin n, (Finset.univ.filter (G.Adj u)).card ≤ (Finset.univ.filter (G.Adj x)).card)
    (hδ : 20 ≤ (Finset.univ.filter (G.Adj u)).card) :
    33 ≤ n := by
  have := dc_K4_free_all_k_ge8_24k_le_7n_add_14 (k := 10) (by omega) G hK4 hnot u hmin (by omega)
  omega

end Erdos628K4FreeC5Clone
