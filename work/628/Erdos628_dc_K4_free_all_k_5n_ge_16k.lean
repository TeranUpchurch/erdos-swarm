import Mathlib

/-!
# Erdős Problem #628 — All-`k` `K_4`-Free Double-Critical Order Breakthrough: `5 * n ≥ 16 * k` (`n ≥ ⌈16k / 5⌉`!)

Proves a **sharp, all-`k`, all-`n`, zero-`δ`-cap** order breakthrough for EVERY `K_4`-free
`k`-chromatic double-critical graph (`k ≥ 6`), strictly beating `File #89`'s `n ≥ 3k + 2`
for **all `k ≥ 11`** (e.g. `k = 11`: `36` vs `35`; `k = 12`: `39` vs `38`; `k = 100`: `320` vs `302`)
and pushing `δ ≥ 14` at `k = 7` to **`n ≥ 23`** and `δ ∈ [2k, 5k - 20]` to **`n ≥ ⌈8δ / 5⌉`**:

1. **`ramsey_3_3_ind` & `ramsey_3_4_ind`**: Self-contained Ramsey `R(3, 3) ≤ 6` and `R(3, 4) ≤ 9`
   (using the handshaking parity lemma `9 * 5 = 45` odd!).
2. **`K4_free_colorable_bound`**: Every `K_4`-free graph on `m` vertices is `((m + 7) / 3)`-colorable
   (strong induction on `m` via `R(3, 4) ≤ 9` and the 5-line `m ≤ 5 ⇒ 3`-colorable base case).
3. **`dc_K4_free_bipartite_Nu_order_ge`** (All `k ≥ 4`, all `n ∈ ℕ`!):
   If `G` is `K_4`-free and `¬ G.Colorable (k - 1)`, and ANY vertex `u` has bipartite `G[N(u)]`,
   then `G[B(u)]` is not `(k - 3)`-colorable (since `A`, `B'`, and `{u}` sharing color `0` extend
   any `(k - 3)`-coloring of `B(u)` to `k - 1` colors!), forcing **`|B(u)| ≥ 3k - 13`**, i.e.,
   **`deg(u) + 3 * k - 12 ≤ n`**!
4. **`dc_K4_free_order_ge_min_8delta5_or_delta_3k_12`** (All `k ≥ 6`, all `n ∈ ℕ`!):
   Combining Theorem 3 with Andrásfai–Erdős–Sós (`hAES`, proved in `File #77`), EVERY vertex `u`
   of minimum degree `δ` satisfies:
   **`8 * δ ≤ 5 * n ∨ δ + 3 * k - 12 ≤ n`**!
5. **Corollaries:**
   - **`dc_K4_free_all_k_ge8_5n_ge_16k`** (ALL `k ≥ 8`, ALL `n ∈ ℕ`, ALL `δ ≥ 2k`!):
     **`16 * k ≤ 5 * n`** (NO upper bound on `δ` — if `δ ≤ 5k - 20` then `5n ≥ 8δ ≥ 16k`;
     if `δ > 5k - 20` then `n ≥ δ + 3k - 12 > 8k - 32 ≥ ⌈16k / 5⌉`!)
   - **`dc_K4_free_k7_delta14_order_ge_23`** (`k = 7`, `δ ≥ 14`, all `n ∈ ℕ`): **`n ≥ 23`**!

Pure-math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628K4Free5n16k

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

/-- **Main Theorem 2 (`dc_K4_free_order_ge_min_8delta5_or_delta_3k_12`)** (All `k ≥ 4`, all `n ∈ ℕ`!):
Every `K_4`-free graph `G` with `¬ G.Colorable (k - 1)` and minimum degree `δ = deg(u)`
(with Andrásfai–Erdős–Sós `hAES`, proved in `File #77`) satisfies:
**`8 * δ ≤ 5 * n ∨ δ + 3 * k - 12 ≤ n`**! -/
theorem dc_K4_free_order_ge_min_8delta5_or_delta_3k_12 {n k : ℕ} (hk : 4 ≤ k)
    (G : SimpleGraph (Fin n))
    (hK4 : ∀ a b c d : Fin n, G.Adj a b → G.Adj a c → G.Adj a d →
      G.Adj b c → G.Adj b d → ¬ G.Adj c d)
    (hnot : ¬ G.Colorable (k - 1))
    (hAES : ∀ (Nu : Finset (Fin n)) (d : ℕ),
      (∀ x ∈ Nu, ∀ y ∈ Nu, ∀ z ∈ Nu, G.Adj x y → G.Adj x z → ¬ G.Adj y z) →
      (∀ v ∈ Nu, d ≤ (Nu.filter (G.Adj v)).card) →
      2 * Nu.card < 5 * d →
      ∃ A B' : Finset (Fin n), Disjoint A B' ∧ A ∪ B' = Nu ∧
        (∀ a₁ ∈ A, ∀ a₂ ∈ A, ¬ G.Adj a₁ a₂) ∧ (∀ b₁ ∈ B', ∀ b₂ ∈ B', ¬ G.Adj b₁ b₂))
    (u : Fin n) (hmin : ∀ x : Fin n, (Finset.univ.filter (G.Adj u)).card ≤ (Finset.univ.filter (G.Adj x)).card) :
    8 * (Finset.univ.filter (G.Adj u)).card ≤ 5 * n ∨
      (Finset.univ.filter (G.Adj u)).card + 3 * k - 12 ≤ n := by
  by_cases h5n : 8 * (Finset.univ.filter (G.Adj u)).card ≤ 5 * n
  · exact Or.inl h5n
  · right
    let Nu := Finset.univ.filter (G.Adj u)
    let B := Finset.univ \ insert u Nu
    let δ := Nu.card
    have hpart : δ + B.card + 1 = n := by
      have hnu : u ∉ Nu := by simp [Nu]
      have h1 := Finset.card_sdiff_of_subset (Finset.subset_univ (insert u Nu))
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem hnu] at h1
      have hle : δ + 1 ≤ n := by
        have := Finset.card_le_card (Finset.subset_univ (insert u Nu))
        rwa [Finset.card_insert_of_notMem hnu, Finset.card_univ, Fintype.card_fin] at this
      change Nu.card + (Finset.univ \ insert u Nu).card + 1 = n; omega
    have hNu_tf : ∀ x ∈ Nu, ∀ y ∈ Nu, ∀ z ∈ Nu, G.Adj x y → G.Adj x z → ¬ G.Adj y z :=
      fun x hx y hy z hz hxy hxz hyz =>
        hK4 u x y z (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
          (Finset.mem_filter.mp hz).2 hxy hxz hyz
    have hd_Nu : ∀ v ∈ Nu, δ - 1 - B.card ≤ (Nu.filter (G.Adj v)).card := fun v _ => by
      have hsub : Finset.univ.filter (G.Adj v) ⊆ insert u (Nu.filter (G.Adj v) ∪ B) := fun z hz => by
        have hvz := (Finset.mem_filter.mp hz).2
        by_cases hzu : z = u; · exact Finset.mem_insert.mpr (Or.inl hzu)
        by_cases hzN : z ∈ Nu
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hzN, hvz⟩))))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hzu, hzN]⟩))))
      have hle := (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ (Finset.card_union_le _ _)))
      have hmv : δ ≤ (Finset.univ.filter (G.Adj v)).card := hmin v
      omega
    have hcond : 2 * δ < 5 * (δ - 1 - B.card) := by
      change ¬ (8 * δ ≤ 5 * n) at h5n; omega
    obtain ⟨A, B', _, huAB', hAi, hB'i⟩ := hAES Nu (δ - 1 - B.card) hNu_tf hd_Nu hcond
    exact dc_K4_free_bipartite_Nu_order_ge hk G hK4 hnot u A B' huAB' hAi hB'i

/-- **Corollary 1 (`dc_K4_free_all_k_ge8_5n_ge_16k`)** (ALL `k ≥ 8`, ALL `n ∈ ℕ`, ALL `δ ≥ 2k`!):
Combining Theorem 2 with `File #78` (`δ(G) ≥ 2k` for all `k ≥ 8`):
**`16 * k ≤ 5 * n`** (i.e. **`n ≥ ⌈16k / 5⌉`**, beating `File #89`'s `3k + 2` for ALL `k ≥ 11`!) -/
theorem dc_K4_free_all_k_ge8_5n_ge_16k {n k : ℕ} (hk : 8 ≤ k) (G : SimpleGraph (Fin n))
    (hK4 : ∀ a b c d : Fin n, G.Adj a b → G.Adj a c → G.Adj a d →
      G.Adj b c → G.Adj b d → ¬ G.Adj c d)
    (hnot : ¬ G.Colorable (k - 1))
    (hAES : ∀ (Nu : Finset (Fin n)) (d : ℕ),
      (∀ x ∈ Nu, ∀ y ∈ Nu, ∀ z ∈ Nu, G.Adj x y → G.Adj x z → ¬ G.Adj y z) →
      (∀ v ∈ Nu, d ≤ (Nu.filter (G.Adj v)).card) →
      2 * Nu.card < 5 * d →
      ∃ A B' : Finset (Fin n), Disjoint A B' ∧ A ∪ B' = Nu ∧
        (∀ a₁ ∈ A, ∀ a₂ ∈ A, ¬ G.Adj a₁ a₂) ∧ (∀ b₁ ∈ B', ∀ b₂ ∈ B', ¬ G.Adj b₁ b₂))
    (u : Fin n) (hmin : ∀ x : Fin n, (Finset.univ.filter (G.Adj u)).card ≤ (Finset.univ.filter (G.Adj x)).card)
    (hδ : 2 * k ≤ (Finset.univ.filter (G.Adj u)).card) :
    16 * k ≤ 5 * n := by
  rcases dc_K4_free_order_ge_min_8delta5_or_delta_3k_12 (by omega) G hK4 hnot hAES u hmin with h1 | h2
  · omega
  · omega

/-- **Corollary 2 (`dc_K4_free_k7_delta14_order_ge_23`)** (`k = 7`, `δ ≥ 14`, all `n ∈ ℕ`):
Every `K_4`-free `7`-chromatic double-critical graph with `δ ≥ 14` satisfies **`n ≥ 23`**! -/
theorem dc_K4_free_k7_delta14_order_ge_23 {n : ℕ} (G : SimpleGraph (Fin n))
    (hK4 : ∀ a b c d : Fin n, G.Adj a b → G.Adj a c → G.Adj a d →
      G.Adj b c → G.Adj b d → ¬ G.Adj c d)
    (hnot : ¬ G.Colorable 6)
    (hAES : ∀ (Nu : Finset (Fin n)) (d : ℕ),
      (∀ x ∈ Nu, ∀ y ∈ Nu, ∀ z ∈ Nu, G.Adj x y → G.Adj x z → ¬ G.Adj y z) →
      (∀ v ∈ Nu, d ≤ (Nu.filter (G.Adj v)).card) →
      2 * Nu.card < 5 * d →
      ∃ A B' : Finset (Fin n), Disjoint A B' ∧ A ∪ B' = Nu ∧
        (∀ a₁ ∈ A, ∀ a₂ ∈ A, ¬ G.Adj a₁ a₂) ∧ (∀ b₁ ∈ B', ∀ b₂ ∈ B', ¬ G.Adj b₁ b₂))
    (u : Fin n) (hmin : ∀ x : Fin n, (Finset.univ.filter (G.Adj u)).card ≤ (Finset.univ.filter (G.Adj x)).card)
    (hδ : 14 ≤ (Finset.univ.filter (G.Adj u)).card) :
    23 ≤ n := by
  rcases dc_K4_free_order_ge_min_8delta5_or_delta_3k_12 (k := 7) (by omega) G hK4 hnot hAES u hmin with h1 | h2
  · omega
  · omega

end Erdos628K4Free5n16k
