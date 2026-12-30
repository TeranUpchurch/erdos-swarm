import Mathlib

/-!
# Erdős Problem #628 — `K_4`-Free `k = 6` Double-Critical: `tf_11_delta4_is_3colorable` & `n ≥ 20` (`n ≥ 21` at `deg = 11`)

Major unconditional breakthroughs toward the open `K_4`-free `6`-chromatic double-critical frontier:

1. **`tf_11_delta4_is_3colorable`** (Pure graph theory, zero axioms!):
   EVERY triangle-free graph `H` on `Fin 11` with `δ(H) ≥ 4` is **`3`-colorable**!
   (Rules out Grötzsch `M_4` in 3 lines: `Δ ≥ 6` leaves `≤ 4` triangle-free vertices;
   `Δ = 5` leaves `C_5`, where every neighbor of `v` has `deg ≤ 1 + α(C_5) = 3 < 4`;
   `Δ = 4` leaves `C_5 ∪ {w}`, forcing `w` complete to `N(v)` and `∑_{r ∈ C_5} deg(r) = 18 < 20`!)
2. **`dc_K4_free_k6_deg_ge12_n_ge_20`** (All `n ∈ ℕ`!):
   In ANY `K_4`-free `6`-chromatic double-critical graph `G` with `δ(G) ≥ 12`, **`n ≥ 20`**!
   (For `n ≤ 19`, Andrásfai–Erdős–Sós forces `G[N(u)]` to be bipartite, killing `δ = 12, n ≤ 18` by
   edge count, `δ = 12, n = 19` by `K_4` from `|N(b₁) ∩ N(b₂) ∩ N(u)| ≥ 8 > 6 = α(G[N(u)])`,
   and all `δ ≥ 13, n ≤ 19` by `2δ - (n - 1) > ⌊δ / 2⌋`!)
3. **`dc_K4_free_k6_deg11_n_ge_21`** (All `n ∈ ℕ`!):
   In ANY `K_4`-free `6`-chromatic double-critical graph with `δ(G) ≥ 11`, a degree-`11` vertex `u`,
   and `4`-regularity of every degree-`11` neighborhood (proved in
   `Erdos628_dc_K4_free_k6_deg11_is_4regular_and_n18.lean` + `tf_11_delta4_is_3colorable`), **`n ≥ 21`**!
   (Eliminates `|B(u)| ≤ 7` via `66 ≤ 9|B|`, and `|B(u)| = 8` via `d₁ + d₂ ≤ 15` on edges of `B(u)`,
   splitting into `H = {b ∈ B : d_b ≥ 8}` independent, forcing `|H| = 6, |L| = 2`, hence
   `deg_G(b) = 11` for `b ∈ H`, hence `d_l ≤ 5` on `L`, giving `∑ d_b ≤ 64 < 66`!)

Combined with `δ(G) ≥ 11` (`Erdos628_dc_K4_free_no_C5_blowup_delta_2k.lean`), this lifts the
unconditional `K_4`-free `k = 6` double-critical order lower bound from **`n ≥ 14` → `n ≥ 20` (`+6`!)**.
Pure-math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628K4FreeK6N20

/-- Helper: every triangle-free graph on `≤ 4` vertices is `2`-colorable. -/
private lemma tf_fin_le4_col2 {m : ℕ} (hm : m ≤ 4) (H : SimpleGraph (Fin m))
    (htf : ∀ x y z : Fin m, H.Adj x y → H.Adj x z → H.Adj y z → False) :
    H.Colorable 2 := by
  by_cases h0 : m ≤ 2
  · refine ⟨Coloring.mk (fun u => ⟨u.val, by omega⟩) ?_⟩
    intro p r hpr heq; exact hpr.ne (Fin.ext (by have := congrArg Fin.val heq; dsimp only at this; exact this))
  by_cases h3 : m = 3
  · subst h3
    have hmk3 : ∀ (f : Fin 3 → Fin 2),
        (H.Adj 0 1 → f 0 ≠ f 1) → (H.Adj 0 2 → f 0 ≠ f 2) → (H.Adj 1 2 → f 1 ≠ f 2) →
        H.Colorable 2 := fun f h01 h02 h12 => by
      refine ⟨Coloring.mk f ?_⟩; intro p r hpr
      fin_cases p <;> fin_cases r
      · exact (H.loopless.irrefl _ hpr).elim
      · exact h01 hpr
      · exact h02 hpr
      · exact (h01 hpr.symm).symm
      · exact (H.loopless.irrefl _ hpr).elim
      · exact h12 hpr
      · exact (h02 hpr.symm).symm
      · exact (h12 hpr.symm).symm
      · exact (H.loopless.irrefl _ hpr).elim
    by_cases e01 : H.Adj 0 1
    · by_cases e02 : H.Adj 0 2
      · exact hmk3 ![0, 1, 1] (fun _ => by decide) (fun _ => by decide) (fun h => (htf 0 1 2 e01 e02 h).elim)
      · exact hmk3 ![0, 1, 0] (fun _ => by decide) (fun h => (e02 h).elim) (fun _ => by decide)
    · exact hmk3 ![0, 0, 1] (fun h => (e01 h).elim) (fun _ => by decide) (fun _ => by decide)
  · have h4 : m = 4 := by omega
    subst h4
    have hmk4 : ∀ (f : Fin 4 → Fin 2),
        (H.Adj 0 1 → f 0 ≠ f 1) → (H.Adj 0 2 → f 0 ≠ f 2) → (H.Adj 0 3 → f 0 ≠ f 3) →
        (H.Adj 1 2 → f 1 ≠ f 2) → (H.Adj 1 3 → f 1 ≠ f 3) → (H.Adj 2 3 → f 2 ≠ f 3) →
        H.Colorable 2 := fun f h01 h02 h03 h12 h13 h23 => by
      refine ⟨Coloring.mk f ?_⟩; intro p r hpr
      fin_cases p <;> fin_cases r
      · exact (H.loopless.irrefl _ hpr).elim
      · exact h01 hpr
      · exact h02 hpr
      · exact h03 hpr
      · exact (h01 hpr.symm).symm
      · exact (H.loopless.irrefl _ hpr).elim
      · exact h12 hpr
      · exact h13 hpr
      · exact (h02 hpr.symm).symm
      · exact (h12 hpr.symm).symm
      · exact (H.loopless.irrefl _ hpr).elim
      · exact h23 hpr
      · exact (h03 hpr.symm).symm
      · exact (h13 hpr.symm).symm
      · exact (h23 hpr.symm).symm
      · exact (H.loopless.irrefl _ hpr).elim
    by_cases e01 : H.Adj 0 1
    · by_cases e23 : H.Adj 2 3
      · by_cases e02 : H.Adj 0 2
        · exact hmk4 ![0, 1, 1, 0] (fun _ => by decide) (fun _ => by decide)
            (fun h => (htf 0 2 3 e02 h e23).elim) (fun h => (htf 0 1 2 e01 e02 h).elim)
            (fun _ => by decide) (fun _ => by decide)
        · by_cases e12 : H.Adj 1 2
          · exact hmk4 ![0, 1, 0, 1] (fun _ => by decide) (fun h => (e02 h).elim)
              (fun _ => by decide) (fun _ => by decide)
              (fun h => (htf 1 2 3 e12 h e23).elim) (fun _ => by decide)
          · by_cases e03 : H.Adj 0 3
            · exact hmk4 ![0, 1, 0, 1] (fun _ => by decide) (fun h => (e02 h).elim)
                (fun _ => by decide) (fun h => (e12 h).elim)
                (fun h => (htf 0 1 3 e01 e03 h).elim) (fun _ => by decide)
            · exact hmk4 ![0, 1, 1, 0] (fun _ => by decide) (fun _ => by decide)
                (fun h => (e03 h).elim) (fun h => (e12 h).elim)
                (fun _ => by decide) (fun _ => by decide)
      · by_cases e02 : H.Adj 0 2 <;> by_cases e03 : H.Adj 0 3
        · exact hmk4 ![0, 1, 1, 1] (fun _ => by decide) (fun _ => by decide) (fun _ => by decide)
            (fun h => (htf 0 1 2 e01 e02 h).elim) (fun h => (htf 0 1 3 e01 e03 h).elim) (fun h => (e23 h).elim)
        · exact hmk4 ![0, 1, 1, 0] (fun _ => by decide) (fun _ => by decide) (fun h => (e03 h).elim)
            (fun h => (htf 0 1 2 e01 e02 h).elim) (fun _ => by decide) (fun h => (e23 h).elim)
        · exact hmk4 ![0, 1, 0, 1] (fun _ => by decide) (fun h => (e02 h).elim) (fun _ => by decide)
            (fun _ => by decide) (fun h => (htf 0 1 3 e01 e03 h).elim) (fun h => (e23 h).elim)
        · exact hmk4 ![0, 1, 0, 0] (fun _ => by decide) (fun h => (e02 h).elim) (fun h => (e03 h).elim)
            (fun _ => by decide) (fun _ => by decide) (fun h => (e23 h).elim)
    · by_cases e23 : H.Adj 2 3
      · by_cases e02 : H.Adj 0 2
        · by_cases e12 : H.Adj 1 2
          · exact hmk4 ![0, 0, 1, 0] (fun h => (e01 h).elim) (fun _ => by decide)
              (fun h => (htf 0 2 3 e02 h e23).elim) (fun _ => by decide)
              (fun h => (htf 1 2 3 e12 h e23).elim) (fun _ => by decide)
          · exact hmk4 ![0, 1, 1, 0] (fun h => (e01 h).elim) (fun _ => by decide)
              (fun h => (htf 0 2 3 e02 h e23).elim) (fun h => (e12 h).elim)
              (fun _ => by decide) (fun _ => by decide)
        · by_cases e12 : H.Adj 1 2
          · exact hmk4 ![1, 0, 1, 0] (fun h => (e01 h).elim) (fun h => (e02 h).elim)
              (fun _ => by decide) (fun _ => by decide)
              (fun h => (htf 1 2 3 e12 h e23).elim) (fun _ => by decide)
          · exact hmk4 ![0, 0, 0, 1] (fun h => (e01 h).elim) (fun h => (e02 h).elim)
              (fun _ => by decide) (fun h => (e12 h).elim)
              (fun _ => by decide) (fun _ => by decide)
      · exact hmk4 ![0, 0, 1, 1] (fun h => (e01 h).elim) (fun _ => by decide)
          (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) (fun h => (e23 h).elim)

/-- Helper: every triangle-free induced subgraph on `≤ 4` vertices is `2`-colorable. -/
private lemma tf_induce_le4_col2 {n : ℕ} (G : SimpleGraph (Fin n)) (R : Finset (Fin n))
    (htf : ∀ x y z : Fin n, G.Adj x y → G.Adj x z → G.Adj y z → False)
    (hR : R.card ≤ 4) : (G.induce (R : Set (Fin n))).Colorable 2 := by
  let e : R ≃ Fin (Fintype.card R) := Fintype.equivFin R
  have hm : Fintype.card R ≤ 4 := by rwa [Fintype.card_coe]
  let H : SimpleGraph (Fin (Fintype.card R)) :=
    { Adj := fun i j => G.Adj (e.symm i).1 (e.symm j).1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩ }
  obtain ⟨c⟩ := tf_fin_le4_col2 hm H (fun x y z h1 h2 h3 => htf _ _ _ h1 h2 h3)
  refine ⟨Coloring.mk (fun u => c (e u)) ?_⟩
  intro p r hpr
  exact c.valid (show H.Adj (e p) (e r) from by
    change G.Adj (e.symm (e p)).1 (e.symm (e r)).1
    rw [e.symm_apply_apply, e.symm_apply_apply]; exact hpr)

/-- Helper: closed walk as `w : ℕ → Fin m`. -/
private def IsClosedWalk {m : ℕ} (H : SimpleGraph (Fin m)) (L : ℕ) (w : ℕ → Fin m) : Prop :=
  w 0 = w L ∧ ∀ i : ℕ, i < L → H.Adj (w i) (w (i + 1))

/-- Every non-bipartite finite graph contains a closed odd walk (reused from File #78). -/
private lemma exists_closed_odd_walk_of_not_bipartite {m : ℕ} (H : SimpleGraph (Fin m))
    (hnot2 : ¬ H.Colorable 2) :
    ∃ L : ℕ, L % 2 = 1 ∧ ∃ w : ℕ → Fin m, IsClosedWalk H L w := by
  by_contra hno; push Not at hno
  have hwalk_concat : ∀ {L₁ L₂ : ℕ} {w₁ w₂ : ℕ → Fin m},
      (∀ i < L₁, H.Adj (w₁ i) (w₁ (i + 1))) →
      (∀ i < L₂, H.Adj (w₂ i) (w₂ (i + 1))) →
      w₁ L₁ = w₂ 0 →
      ∃ w : ℕ → Fin m, w 0 = w₁ 0 ∧ w (L₁ + L₂) = w₂ L₂ ∧
        ∀ i < L₁ + L₂, H.Adj (w i) (w (i + 1)) := by
    intro L₁ L₂ w₁ w₂ hw₁ hw₂ hjoin
    refine ⟨fun i => if i ≤ L₁ then w₁ i else w₂ (i - L₁), by simp, ?_, ?_⟩
    · by_cases hL2 : L₂ = 0
      · subst hL2; simp [hjoin]
      · simp [show ¬ (L₁ + L₂ ≤ L₁) by omega]
    · intro i hi
      by_cases hi1 : i + 1 ≤ L₁
      · simp only [if_pos (by omega : i ≤ L₁), if_pos hi1]; exact hw₁ i (by omega)
      · by_cases hi0 : i ≤ L₁
        · have hi_eq : i = L₁ := by omega
          rw [hi_eq]; simp only [if_pos (le_refl L₁), if_neg (by omega : ¬ (L₁ + 1 ≤ L₁)), hjoin]
          rw [show L₁ + 1 - L₁ = 1 by omega]; exact hw₂ 0 (by omega)
        · simp only [if_neg hi0, if_neg hi1]
          rw [show i + 1 - L₁ = (i - L₁) + 1 by omega]; exact hw₂ (i - L₁) (by omega)
  have hwalk_rev : ∀ {L : ℕ} {w : ℕ → Fin m},
      (∀ i < L, H.Adj (w i) (w (i + 1))) →
      ∃ w' : ℕ → Fin m, w' 0 = w L ∧ w' L = w 0 ∧
        ∀ i < L, H.Adj (w' i) (w' (i + 1)) := by
    intro L w hw
    refine ⟨fun i => w (L - i), by simp, by simp, fun i hi => ?_⟩
    dsimp only; rw [show L - i = (L - (i + 1)) + 1 by omega]; exact (hw (L - (i + 1)) (by omega)).symm
  have hsame_parity : ∀ {a b : Fin m} {L₁ L₂ : ℕ} {w₁ w₂ : ℕ → Fin m},
      w₁ 0 = a → w₁ L₁ = b → (∀ i < L₁, H.Adj (w₁ i) (w₁ (i + 1))) →
      w₂ 0 = a → w₂ L₂ = b → (∀ i < L₂, H.Adj (w₂ i) (w₂ (i + 1))) →
      L₁ % 2 = L₂ % 2 := by
    intro a b L₁ L₂ w₁ w₂ h10 h1L hw1 h20 h2L hw2
    by_contra hne
    obtain ⟨w2r, h2r0, h2rL, hw2r⟩ := hwalk_rev hw2
    obtain ⟨wc, hc0, hcL, hwc⟩ := hwalk_concat hw1 hw2r (h1L.trans (h2L.symm.trans h2r0.symm))
    exact hno (L₁ + L₂) (by omega) wc ⟨by rw [hc0, h10, ← h20, ← h2rL, ← hcL], hwc⟩
  let Reach (a b : Fin m) : Prop :=
    ∃ L : ℕ, ∃ w : ℕ → Fin m, w 0 = a ∧ w L = b ∧ ∀ i < L, H.Adj (w i) (w (i + 1))
  have hReach_refl : ∀ a : Fin m, Reach a a := fun a => ⟨0, fun _ => a, rfl, rfl, fun _ h => by omega⟩
  have hReach_symm : ∀ {a b : Fin m}, Reach a b → Reach b a := by
    rintro a b ⟨L, w, h0, hL, hw⟩
    obtain ⟨w', h0', hL', hw'⟩ := hwalk_rev hw; exact ⟨L, w', h0'.trans hL, hL'.trans h0, hw'⟩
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
      have hi0 : i = 0 := by omega
      simp [hi0, huv]⟩
    have hcomp_eq : comp u = comp v := by
      ext z; simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => hReach_trans (hReach_symm hruv) h, fun h => hReach_trans hruv h⟩
    simp only [rep, hcomp_eq]
  let colFun : Fin m → Fin 2 := fun v =>
    ⟨(Classical.choose (hrep_reach v)) % 2, Nat.mod_lt _ (by omega)⟩
  apply hnot2; refine ⟨Coloring.mk colFun ?_⟩
  intro u v huv hcol
  obtain ⟨wu, hwu0, hwuL, hwu⟩ := Classical.choose_spec (hrep_reach u)
  obtain ⟨wv, hwv0, hwvL, hwv⟩ := Classical.choose_spec (hrep_reach v)
  obtain ⟨wuv, hwuv0, hwuvL, hwuv⟩ := hwalk_concat (L₂ := 1) (w₂ := fun j => if j = 0 then u else v) hwu
    (fun i hi => by
      have hi0 : i = 0 := by omega
      simp [hi0, huv])
    hwuL
  have hpar : (Classical.choose (hrep_reach u) + 1) % 2 = (Classical.choose (hrep_reach v)) % 2 :=
    hsame_parity (hwuv0.trans (hwu0.trans (hrep_adj huv))) hwuvL hwuv hwv0 hwvL hwv
  have hval : (Classical.choose (hrep_reach u)) % 2 = (Classical.choose (hrep_reach v)) % 2 :=
    congrArg Fin.val hcol
  omega

/-- Helper: every triangle-free non-bipartite induced subgraph on `≤ 6` vertices contains a `C_5`. -/
private lemma exists_C5_of_tf_le6_not_bip {n : ℕ} (G : SimpleGraph (Fin n)) (R : Finset (Fin n))
    (htf : ∀ x y z : Fin n, G.Adj x y → G.Adj x z → G.Adj y z → False)
    (hR : R.card ≤ 6) (hnot2 : ¬ (G.induce (R : Set (Fin n))).Colorable 2) :
    ∃ r : Fin 5 → Fin n,
      (∀ i : Fin 5, r i ∈ R) ∧
      Function.Injective r ∧
      (∀ i : Fin 5, G.Adj (r i) (r ⟨(i.val + 1) % 5, by omega⟩)) := by
  let e : R ≃ Fin (Fintype.card R) := Fintype.equivFin R
  let H : SimpleGraph (Fin (Fintype.card R)) :=
    { Adj := fun i j => G.Adj (e.symm i).1 (e.symm j).1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩ }
  have hnot2H : ¬ H.Colorable 2 := fun ⟨c⟩ => hnot2 ⟨Coloring.mk (fun u => c (e u)) (by
    intro p r hpr
    exact c.valid (show H.Adj (e p) (e r) from by
      change G.Adj (e.symm (e p)).1 (e.symm (e r)).1
      rw [e.symm_apply_apply, e.symm_apply_apply]; exact hpr))⟩
  have hex : ∃ L : ℕ, L % 2 = 1 ∧ ∃ w : ℕ → Fin (Fintype.card R), IsClosedWalk H L w :=
    exists_closed_odd_walk_of_not_bipartite H hnot2H
  let L := Nat.find hex
  obtain ⟨hL_odd, w, h0L, hw⟩ := Nat.find_spec hex
  have hL_min : ∀ L' : ℕ, L' % 2 = 1 → (∃ w', IsClosedWalk H L' w') → L ≤ L' :=
    fun L' h1 h2 => Nat.find_min' hex ⟨h1, h2⟩
  have hdist : ∀ i j : ℕ, i < j → j < L → w i ≠ w j := by
    intro i j hij hjL heq
    let w1 : ℕ → Fin (Fintype.card R) := fun t => w (i + t)
    have hc1 : IsClosedWalk H (j - i) w1 :=
      ⟨by dsimp [w1]; rw [show i + (j - i) = j by omega]; exact heq,
       fun t ht => by dsimp [w1]; rw [show i + (t + 1) = (i + t) + 1 by omega]; exact hw (i + t) (by omega)⟩
    let w2 : ℕ → Fin (Fintype.card R) := fun t => if t ≤ L - j then w (j + t) else w (t - (L - j))
    have hc2 : IsClosedWalk H (L - (j - i)) w2 := by
      constructor
      · dsimp only [w2]
        by_cases hle' : L - (j - i) ≤ L - j
        · have hi0 : i = 0 := by omega
          simp only [Nat.zero_le, ite_true, Nat.add_zero, if_pos hle']
          rw [show j + (L - (j - i)) = L by omega, ← h0L, ← hi0, heq]
        · simp only [Nat.zero_le, ite_true, Nat.add_zero, if_neg hle']
          rw [show L - (j - i) - (L - j) = i by omega]; exact heq.symm
      · intro t ht
        dsimp [w2]
        by_cases h1 : t + 1 ≤ L - j
        · rw [if_pos (by omega : t ≤ L - j), if_pos h1, show j + (t + 1) = (j + t) + 1 by omega]
          exact hw (j + t) (by omega)
        · by_cases h0 : t ≤ L - j
          · have ht_eq : t = L - j := by omega
            subst ht_eq
            rw [if_pos (le_refl _), if_neg (by omega), show j + (L - j) = L by omega, ← h0L,
                show L - j + 1 - (L - j) = 1 by omega]
            exact hw 0 (by omega)
          · rw [if_neg h0, if_neg h1, show t + 1 - (L - j) = (t - (L - j)) + 1 by omega]
            exact hw (t - (L - j)) (by omega)
    by_cases hpar : (j - i) % 2 = 1
    · exact absurd (hL_min (j - i) hpar ⟨w1, hc1⟩) (by omega)
    · exact absurd (hL_min (L - (j - i)) (by omega) ⟨w2, hc2⟩) (by omega)
  have hL_le6 : L ≤ 6 := by
    by_contra hgt
    let f : Fin L → Fin (Fintype.card R) := fun i => w i.val
    have hf_inj : Function.Injective f := fun i j hij => by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt'
      · exact hdist i.val j.val hlt j.isLt hij
      · exact hdist j.val i.val hgt' i.isLt hij.symm
    have hle := Fintype.card_le_of_injective f hf_inj
    rw [Fintype.card_fin, Fintype.card_fin, Fintype.card_coe] at hle; omega
  have hL5 : L = 5 := by
    have hne1 : L ≠ 1 := fun h1 => by
      have hadj := hw 0 (by omega)
      have h1' : Nat.find hex = 1 := h1
      rw [h0L, h1'] at hadj; exact H.loopless.irrefl _ hadj
    have hne3 : L ≠ 3 := fun h3 => by
      have h01 := hw 0 (by omega)
      have h12 := hw 1 (by omega)
      have h23 := hw 2 (by omega)
      have h30 : w 3 = w 0 := h3 ▸ h0L.symm
      rw [h30] at h23; exact htf _ _ _ h01 h23.symm h12
    omega
  refine ⟨fun i => (e.symm (w i.val)).1, fun i => (e.symm (w i.val)).2, ?_, ?_⟩
  · intro i j hij
    have hwij : w i.val = w j.val := e.symm.injective (Subtype.ext hij)
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt'
    · exact hdist i.val j.val hlt (by omega) hwij
    · exact hdist j.val i.val hgt' (by omega) hwij.symm
  · intro i
    have hadj := hw i.val (by omega)
    by_cases h4 : i.val = 4
    · change G.Adj (e.symm (w i.val)).1 (e.symm (w ((i.val + 1) % 5))).1
      rw [show (i.val + 1) % 5 = 0 by omega, h0L]
      have h5' : Nat.find hex = i.val + 1 := by omega
      rw [h5']; exact hadj
    · have hi1 : ((i.val + 1) % 5) = i.val + 1 := by omega
      change G.Adj (e.symm (w i.val)).1 (e.symm (w ((i.val + 1) % 5))).1
      rw [hi1]; exact hadj

/-- Helper: in any `C_5` inside a triangle-free graph `H`, every vertex `u` has at most `2`
neighbors on `C_5` (`α(C_5) = 2`). -/
private lemma C5_nbrs_le2 {n : ℕ} (H : SimpleGraph (Fin n))
    (htf : ∀ x y z : Fin n, H.Adj x y → H.Adj x z → H.Adj y z → False)
    (r : Fin 5 → Fin n) (hr_inj : Function.Injective r)
    (hr_cyc : ∀ i : Fin 5, H.Adj (r i) (r ⟨(i.val + 1) % 5, by omega⟩))
    (u : Fin n) :
    ((Finset.univ.image r).filter (H.Adj u)).card ≤ 2 := by
  let S := Finset.univ.filter (fun i : Fin 5 => H.Adj u (r i))
  have hS_eq : ((Finset.univ.image r).filter (H.Adj u)).card = S.card := by
    have : (Finset.univ.image r).filter (H.Adj u) = S.image r := by
      ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, S]
      constructor
      · rintro ⟨⟨i, rfl⟩, h⟩; exact ⟨i, h, rfl⟩
      · rintro ⟨i, h, rfl⟩; exact ⟨⟨i, rfl⟩, h⟩
    rw [this, Finset.card_image_of_injective _ hr_inj]
  rw [hS_eq]
  have hno_consec : ∀ i : Fin 5, ¬ (i ∈ S ∧ (⟨(i.val + 1) % 5, by omega⟩ : Fin 5) ∈ S) := by
    rintro i ⟨h1, h2⟩
    exact htf u (r i) (r ⟨(i.val + 1) % 5, by omega⟩) (Finset.mem_filter.mp h1).2
      (Finset.mem_filter.mp h2).2 (hr_cyc i)
  by_contra hgt
  have hcard : 3 ≤ S.card := by omega
  have h0 : ¬ ((0 : Fin 5) ∈ S ∧ (1 : Fin 5) ∈ S) := hno_consec 0
  have h1 : ¬ ((1 : Fin 5) ∈ S ∧ (2 : Fin 5) ∈ S) := hno_consec 1
  have h2 : ¬ ((2 : Fin 5) ∈ S ∧ (3 : Fin 5) ∈ S) := hno_consec 2
  have h3 : ¬ ((3 : Fin 5) ∈ S ∧ (4 : Fin 5) ∈ S) := hno_consec 3
  have h4 : ¬ ((4 : Fin 5) ∈ S ∧ (0 : Fin 5) ∈ S) := hno_consec 4
  have hsum : (if (0 : Fin 5) ∈ S then 1 else 0) + (if (1 : Fin 5) ∈ S then 1 else 0) +
      (if (2 : Fin 5) ∈ S then 1 else 0) + (if (3 : Fin 5) ∈ S then 1 else 0) +
      (if (4 : Fin 5) ∈ S then 1 else 0) = S.card := by
    have h1 : S.card = ∑ i : Fin 5, (if i ∈ S then 1 else 0) := by
      rw [← Finset.sum_filter]; simp
    rw [h1, show (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} by decide]
    simp only [Finset.sum_insert (by decide : (0 : Fin 5) ∉ ({1, 2, 3, 4} : Finset (Fin 5))),
               Finset.sum_insert (by decide : (1 : Fin 5) ∉ ({2, 3, 4} : Finset (Fin 5))),
               Finset.sum_insert (by decide : (2 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))),
               Finset.sum_insert (by decide : (3 : Fin 5) ∉ ({4} : Finset (Fin 5))),
               Finset.sum_singleton]; omega
  by_cases c0 : (0 : Fin 5) ∈ S <;> by_cases c1 : (1 : Fin 5) ∈ S <;> by_cases c2 : (2 : Fin 5) ∈ S <;> by_cases c3 : (3 : Fin 5) ∈ S <;> by_cases c4 : (4 : Fin 5) ∈ S <;> simp [c0, c1, c2, c3, c4] at hsum h0 h1 h2 h3 h4 <;> omega

/-- **Theorem 1 (`tf_11_delta4_is_3colorable`)** (Pure graph theory, zero axioms!):
EVERY triangle-free graph `H` on `Fin 11` with `δ(H) ≥ 4` is **`3`-colorable**!
(Completely eliminates the Grötzsch graph `M_4` since `δ(M_4) = 3`!) -/
theorem tf_11_delta4_is_3colorable (H : SimpleGraph (Fin 11))
    (htf : ∀ x y z : Fin 11, H.Adj x y → H.Adj x z → H.Adj y z → False)
    (hdelta : ∀ x : Fin 11, 4 ≤ (Finset.univ.filter (fun w : Fin 11 => H.Adj x w)).card) :
    H.Colorable 3 := by
  have hcol3_of_bip_R : ∀ v : Fin 11,
      let R := Finset.univ \ insert v (Finset.univ.filter (H.Adj v))
      (H.induce (R : Set (Fin 11))).Colorable 2 → H.Colorable 3 := by
    intro v R ⟨cR⟩
    let dFun : Fin 11 → Fin 3 := fun x =>
      if hx : x ∈ R then ⟨(cR ⟨x, hx⟩).val, by have := (cR ⟨x, hx⟩).isLt; omega⟩
      else if x = v then ⟨0, by omega⟩
      else ⟨2, by omega⟩
    refine ⟨Coloring.mk dFun ?_⟩
    intro a b hab heq
    have hv := congrArg Fin.val heq
    by_cases haR : a ∈ R <;> by_cases hbR : b ∈ R
    · dsimp only [dFun] at hv; rw [dif_pos haR, dif_pos hbR] at hv; dsimp at hv
      exact cR.valid (show (H.induce (R : Set (Fin 11))).Adj ⟨a, haR⟩ ⟨b, hbR⟩ from hab) (Fin.ext hv)
    · dsimp only [dFun] at hv; rw [dif_pos haR, dif_neg hbR] at hv; dsimp at hv
      have hlt := (cR ⟨a, haR⟩).isLt
      by_cases hbv : b = v
      · subst hbv
        exact (Finset.mem_sdiff.mp haR).2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩)))
      · rw [if_neg hbv] at hv; dsimp at hv; omega
    · dsimp only [dFun] at hv; rw [dif_neg haR, dif_pos hbR] at hv; dsimp at hv
      have hlt := (cR ⟨b, hbR⟩).isLt
      by_cases hav : a = v
      · subst hav
        exact (Finset.mem_sdiff.mp hbR).2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)))
      · rw [if_neg hav] at hv; dsimp at hv; omega
    · by_cases hav : a = v
      · subst hav
        have hbv : b ≠ a := hab.ne.symm
        dsimp only [dFun] at hv; rw [dif_neg haR, dif_neg hbR, if_pos rfl, if_neg hbv] at hv; simp at hv
      · by_cases hbv : b = v
        · subst hbv
          dsimp only [dFun] at hv; rw [dif_neg haR, dif_neg hbR, if_neg hav, if_pos rfl] at hv; simp at hv
        · have hva' : H.Adj v a := by
            by_contra hn; exact haR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
              simp [hav, hn]⟩)
          have hvb' : H.Adj v b := by
            by_contra hn; exact hbR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
              simp [hbv, hn]⟩)
          exact htf v a b hva' hvb' hab
  have hR_card : ∀ v : Fin 11,
      (Finset.univ \ insert v (Finset.univ.filter (H.Adj v))).card +
      (Finset.univ.filter (H.Adj v)).card = 10 := fun v => by
    have hnv : v ∉ Finset.univ.filter (H.Adj v) := by simp
    have h1 := Finset.card_sdiff_of_subset (Finset.subset_univ (insert v (Finset.univ.filter (H.Adj v))))
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem hnv] at h1
    have hle : (Finset.univ.filter (H.Adj v)).card ≤ 10 := by
      have := Finset.card_le_card (show Finset.univ.filter (H.Adj v) ⊆ Finset.univ.erase v from
        fun w hw => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2.ne.symm, Finset.mem_univ _⟩)
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
      exact this
    omega
  -- Case 1: some `v` has `deg(v) ≥ 6` (`|R| ≤ 4` ⇒ `2`-colorable!).
  by_cases h6 : ∃ v : Fin 11, 6 ≤ (Finset.univ.filter (H.Adj v)).card
  · obtain ⟨v, hv6⟩ := h6
    have hRc := hR_card v
    have hle4 : (Finset.univ \ insert v (Finset.univ.filter (H.Adj v))).card ≤ 4 := by omega
    exact hcol3_of_bip_R v (tf_induce_le4_col2 H _ htf hle4)
  push Not at h6
  -- Case 2: some `v` has `deg(v) = 5` (`|R| = 5`, non-bipartite ⇒ `R = C_5` ⇒ `deg(u) ≤ 3 < 4`!).
  by_cases h5 : ∃ v : Fin 11, (Finset.univ.filter (H.Adj v)).card = 5
  · obtain ⟨v, hv5⟩ := h5
    let R := Finset.univ \ insert v (Finset.univ.filter (H.Adj v))
    have hR5 : R.card = 5 := by have hrc := hR_card v; change R.card + (Finset.univ.filter (H.Adj v)).card = 10 at hrc; omega
    by_cases hbip : (H.induce (R : Set (Fin 11))).Colorable 2
    · exact hcol3_of_bip_R v hbip
    obtain ⟨r, hrR, hr_inj, hr_cyc⟩ := exists_C5_of_tf_le6_not_bip H R htf (by omega) hbip
    have hC5_eq : Finset.univ.image r = R :=
      Finset.eq_of_subset_of_card_le
        (fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hrR i)
        (by rw [Finset.card_image_of_injective _ hr_inj, Finset.card_fin, hR5])
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter (H.Adj v)).card by omega)
    have hvu : H.Adj v u := (Finset.mem_filter.mp hu).2
    have hsub : Finset.univ.filter (H.Adj u) ⊆ insert v (R.filter (H.Adj u)) := fun z hz => by
      have huz := (Finset.mem_filter.mp hz).2
      by_cases hzv : z = v
      · exact Finset.mem_insert.mpr (Or.inl hzv)
      · have hnvz : ¬ H.Adj v z := fun h => htf v u z hvu h huz
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hzv, hnvz]⟩, huz⟩))
    have hle1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have hle2 : (R.filter (H.Adj u)).card ≤ 2 := by rw [← hC5_eq]; exact C5_nbrs_le2 H htf r hr_inj hr_cyc u
    have hge4 : 4 ≤ (Finset.univ.filter (H.Adj u)).card := by convert hdelta u
    omega
  push Not at h5
  -- Case 3: `H` is `4`-regular! Take `v = 0` (`|N(0)| = 4`, `|R| = 6`).
  have h4reg : ∀ x : Fin 11, (Finset.univ.filter (H.Adj x)).card = 4 := fun x => by
    have hge : 4 ≤ (Finset.univ.filter (H.Adj x)).card := by convert hdelta x
    have hlt := h6 x; have hne := h5 x; omega
  let N0 := Finset.univ.filter (H.Adj 0)
  let R := Finset.univ \ insert 0 N0
  have hN0_4 : N0.card = 4 := h4reg 0
  have hR6 : R.card = 6 := by have hc0 := hR_card 0; change R.card + N0.card = 10 at hc0; omega
  by_cases hbip : (H.induce (R : Set (Fin 11))).Colorable 2
  · exact hcol3_of_bip_R 0 hbip
  obtain ⟨r, hrR, hr_inj, hr_cyc⟩ := exists_C5_of_tf_le6_not_bip H R htf (by omega) hbip
  let C5 := Finset.univ.image r
  have hC5_sub : C5 ⊆ R := fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hrR i
  have hC5_5 : C5.card = 5 := by rw [Finset.card_image_of_injective _ hr_inj, Finset.card_fin]
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp
    (show (R \ C5).card = 1 by rw [Finset.card_sdiff_of_subset hC5_sub, hR6, hC5_5])
  have hw_mem : w ∈ R \ C5 := by rw [hw_eq]; simp
  have hwR : w ∈ R := (Finset.mem_sdiff.mp hw_mem).1
  have hw_nC : w ∉ C5 := (Finset.mem_sdiff.mp hw_mem).2
  -- Every `u ∈ N0` hits `0`, hits `≤ 2` of `C5`, and has `deg(u) = 4`, so `u` hits `w` AND EXACTLY `2` of `C5`!
  have hu_split : ∀ u ∈ N0, H.Adj u w ∧ (C5.filter (H.Adj u)).card = 2 := fun u hu => by
    have h0u : H.Adj 0 u := (Finset.mem_filter.mp hu).2
    have hsub : Finset.univ.filter (H.Adj u) ⊆ insert 0 (insert w (C5.filter (H.Adj u))) := fun z hz => by
      have huz := (Finset.mem_filter.mp hz).2
      by_cases hz0 : z = 0; · exact Finset.mem_insert.mpr (Or.inl hz0)
      by_cases hzw : z = w; · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl hzw)))
      have hn0z : ¬ H.Adj 0 z := fun h => htf 0 u z h0u h huz
      have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hz0, hn0z, N0]⟩
      have hzC : z ∈ C5 := by
        by_contra hnc; have : z ∈ R \ C5 := Finset.mem_sdiff.mpr ⟨hzR, hnc⟩
        rw [hw_eq] at this; exact hzw (Finset.mem_singleton.mp this)
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hzC, huz⟩))))
    have hle1 : (Finset.univ.filter (H.Adj u)).card ≤ 2 + (C5.filter (H.Adj u)).card := by
      have h := Finset.card_le_card hsub
      have h2 := (Finset.card_insert_le 0 (insert w (C5.filter (H.Adj u)))).trans
        (Nat.succ_le_succ (Finset.card_insert_le w (C5.filter (H.Adj u))))
      omega
    have hle2 : (C5.filter (H.Adj u)).card ≤ 2 := C5_nbrs_le2 H htf r hr_inj hr_cyc u
    have hu4 := h4reg u
    have hC2 : (C5.filter (H.Adj u)).card = 2 := by omega
    have huw : H.Adj u w := by
      by_contra hnuw
      have hsub' : Finset.univ.filter (H.Adj u) ⊆ insert 0 (C5.filter (H.Adj u)) := fun z hz => by
        rcases Finset.mem_insert.mp (hsub hz) with rfl | h
        · exact Finset.mem_insert.mpr (Or.inl rfl)
        · rcases Finset.mem_insert.mp h with rfl | h'
          · exact (hnuw (Finset.mem_filter.mp hz).2).elim
          · exact Finset.mem_insert.mpr (Or.inr h')
      have := (Finset.card_le_card hsub').trans (Finset.card_insert_le _ _); omega
    exact ⟨huw, hC2⟩
  -- Hence `w` hits all `4` vertices of `N0`, so (since `deg(w) = 4`) `w` misses ALL of `C5`!
  have hw_miss_C5 : ∀ z ∈ C5, ¬ H.Adj z w := fun z hz hzw => by
    have hN0_eq : N0 = Finset.univ.filter (H.Adj w) :=
      Finset.eq_of_subset_of_card_le
        (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hu_split u hu).1.symm⟩)
        (by rw [h4reg w, hN0_4])
    have hmem : z ∈ N0 := by rw [hN0_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzw.symm⟩
    exact (Finset.mem_sdiff.mp (hC5_sub hz)).2 (Finset.mem_insert.mpr (Or.inr hmem))
  -- Double count edges between `C5` and `N0`: `∑_{z ∈ C5} deg_{N0}(z) = 4 * 2 = 8`, yet each `z ∈ C5`
  -- has `deg_{N0}(z) = deg_H(z) - deg_{C5}(z) ≥ 4 - 2 = 2` (sum `≥ 10`)! Contradiction!
  have hdeg_C5_eq : ∀ z ∈ C5, 2 ≤ (N0.filter (H.Adj z)).card := fun z hz => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    let ip : Fin 5 := ⟨(i.val + 4) % 5, by omega⟩
    let inx : Fin 5 := ⟨(i.val + 1) % 5, by omega⟩
    have hsub : Finset.univ.filter (H.Adj (r i)) ⊆ insert (r ip) (insert (r inx) (N0.filter (H.Adj (r i)))) :=
      fun x hx => by
        have hrx := (Finset.mem_filter.mp hx).2
        by_cases hx0 : x = 0
        · exact ((Finset.mem_sdiff.mp (hrR i)).2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hx0 ▸ hrx).symm⟩)))).elim
        by_cases hxN : x ∈ N0
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hxN, hrx⟩))))
        have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hx0, hxN]⟩
        have hxC : x ∈ C5 := by
          by_contra hnc; have : x ∈ R \ C5 := Finset.mem_sdiff.mpr ⟨hxR, hnc⟩
          rw [hw_eq] at this; exact hw_miss_C5 (r i) hz (Finset.mem_singleton.mp this ▸ hrx)
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxC
        -- Since `H` is triangle-free, `r j` cannot be at distance 2 from `r i` on `C_5`!
        have hne_i : j ≠ i := fun h => H.loopless.irrefl _ (h ▸ hrx)
        have hdist2 : j = ip ∨ j = inx := by
          by_contra hnot; push Not at hnot
          have hstep : j.val = (i.val + 2) % 5 ∨ j.val = (i.val + 3) % 5 := by
            have := i.isLt; have := j.isLt
            have h1 : j.val ≠ i.val := Fin.val_ne_of_ne hne_i
            have h2 : j.val ≠ (i.val + 4) % 5 := Fin.val_ne_of_ne hnot.1
            have h3 : j.val ≠ (i.val + 1) % 5 := Fin.val_ne_of_ne hnot.2
            omega
          rcases hstep with h2 | h3
          · have hj_eq : j = ⟨((⟨(i.val + 1) % 5, by omega⟩ : Fin 5).val + 1) % 5, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hj_eq] at hrx
            exact htf (r i) (r ⟨(i.val + 1) % 5, by omega⟩)
              (r ⟨((⟨(i.val + 1) % 5, by omega⟩ : Fin 5).val + 1) % 5, by omega⟩)
              (hr_cyc i) hrx (hr_cyc ⟨(i.val + 1) % 5, by omega⟩)
          · have h1 := hr_cyc j
            have h2 := hr_cyc ⟨(j.val + 1) % 5, by omega⟩
            have hi_eq' : (⟨((⟨(j.val + 1) % 5, by omega⟩ : Fin 5).val + 1) % 5, by omega⟩ : Fin 5) = i :=
              Fin.ext (by dsimp only; omega)
            rw [hi_eq'] at h2
            exact htf (r j) (r ⟨(j.val + 1) % 5, by omega⟩) (r i) h1 hrx.symm h2
        rcases hdist2 with rfl | rfl
        · exact Finset.mem_insert.mpr (Or.inl rfl)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl rfl)))
    have h4 := h4reg (r i)
    have hle := Finset.card_le_card hsub
    have h2 := (Finset.card_insert_le (r ip) (insert (r inx) (N0.filter (H.Adj (r i))))).trans
      (Nat.succ_le_succ (Finset.card_insert_le (r inx) (N0.filter (H.Adj (r i)))))
    omega
  have hsum_lo : 10 ≤ ∑ z ∈ C5, (N0.filter (H.Adj z)).card := by
    calc 10 = ∑ _z ∈ C5, 2 := by simp [hC5_5]
      _ ≤ ∑ z ∈ C5, (N0.filter (H.Adj z)).card := Finset.sum_le_sum hdeg_C5_eq
  have hsum_eq : ∑ z ∈ C5, (N0.filter (H.Adj z)).card = ∑ u ∈ N0, (C5.filter (H.Adj u)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => ?_
    by_cases h : H.Adj z u
    · have h' : H.Adj u z := h.symm; simp [h, h']
    · have h' : ¬ H.Adj u z := fun hx => h hx.symm; simp [h, h']
  have hsum_hi : ∑ u ∈ N0, (C5.filter (H.Adj u)).card = 8 := by
    calc ∑ u ∈ N0, (C5.filter (H.Adj u)).card
        = ∑ _u ∈ N0, 2 := Finset.sum_congr rfl fun u hu => (hu_split u hu).2
      _ = 8 := by simp [hN0_4]
  omega

/-- **Theorem 2 (`dc_K4_free_k6_deg11_n_ge_21`)** (All `n ∈ ℕ`!):
Given `δ(G) ≥ 11`, a vertex `u` with `deg(u) = 11`, `4`-regularity of every degree-`11`
neighborhood (File #87 + `tf_11_delta4_is_3colorable`), `|N(u) \ N(b)| ≥ 2` (File #38), and
`δ(G[B(u)]) ≥ 2` + triangle membership (File #39), ANY `K_4`-free `6`-chromatic double-critical
graph has **`n ≥ 21`**! -/
theorem dc_K4_free_k6_deg11_n_ge_21 {n : ℕ} (G : SimpleGraph (Fin n))
    (hK4 : ∀ a b c d : Fin n, G.Adj a b → G.Adj a c → G.Adj a d →
      G.Adj b c → G.Adj b d → ¬ G.Adj c d)
    (hdelta11 : ∀ x : Fin n, 11 ≤ (Finset.univ.filter (G.Adj x)).card)
    (h4reg11 : ∀ x : Fin n, (Finset.univ.filter (G.Adj x)).card = 11 →
      ∀ y : Fin n, G.Adj x y → (Finset.univ.filter (fun z : Fin n => G.Adj x z ∧ G.Adj y z)).card = 4)
    (hmiss2 : ∀ x b : Fin n, x ≠ b → ¬ G.Adj x b →
      2 ≤ ((Finset.univ.filter (G.Adj x)) \ (Finset.univ.filter (G.Adj b))).card)
    (hB_tri : ∀ x b : Fin n, x ≠ b → ¬ G.Adj x b →
      ∃ b₁ b₂ : Fin n, b₁ ≠ x ∧ ¬ G.Adj x b₁ ∧ b₂ ≠ x ∧ ¬ G.Adj x b₂ ∧
        G.Adj b b₁ ∧ G.Adj b b₂ ∧ G.Adj b₁ b₂)
    (halpha4 : ∀ x : Fin n, (Finset.univ.filter (G.Adj x)).card = 11 →
      ∀ I : Finset (Fin n), I ⊆ Finset.univ.filter (G.Adj x) →
        (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card ≤ 4)
    (u : Fin n) (hu11 : (Finset.univ.filter (G.Adj u)).card = 11) :
    21 ≤ n := by
  let Nu := Finset.univ.filter (G.Adj u)
  let B := Finset.univ \ insert u Nu
  have hpart : Nu.card + B.card + 1 = n := by
    have hnu : u ∉ Nu := by simp [Nu]
    have h1 := Finset.card_sdiff_of_subset (Finset.subset_univ (insert u Nu))
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem hnu] at h1
    change Nu.card + (Finset.univ \ insert u Nu).card + 1 = n
    have hle : Nu.card + 1 ≤ n := by
      have := Finset.card_le_card (Finset.subset_univ (insert u Nu))
      rwa [Finset.card_insert_of_notMem hnu, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hd_u : ∀ v ∈ Nu, 6 ≤ (B.filter (G.Adj v)).card := fun v hv => by
    have huv : G.Adj u v := (Finset.mem_filter.mp hv).2
    have hsub : Finset.univ.filter (G.Adj v) ⊆
        insert u ((Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)) ∪ B.filter (G.Adj v)) := by
      intro z hz; have hvz := (Finset.mem_filter.mp hz).2
      by_cases hzu : z = u; · exact Finset.mem_insert.mpr (Or.inl hzu)
      by_cases hzN : G.Adj u z
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzN, hvz⟩))))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hzu, hzN, Nu]⟩, hvz⟩))))
    have hle := (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ (Finset.card_union_le _ _)))
    have hv11 := hdelta11 v
    have hcn4 := h4reg11 u hu11 v huv
    omega
  have hd_B_le9 : ∀ b ∈ B, (Nu.filter (G.Adj b)).card ≤ 9 := fun b hb => by
    have hbu : u ≠ b := fun h => (Finset.mem_sdiff.mp hb).2 (Finset.mem_insert.mpr (Or.inl h.symm))
    have hnub : ¬ G.Adj u b := fun h => (Finset.mem_sdiff.mp hb).2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
    have hm := hmiss2 u b hbu hnub
    have heq : Nu \ Finset.univ.filter (G.Adj b) = Nu \ Nu.filter (G.Adj b) := by
      ext z; simp [Nu]; tauto
    rw [heq, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at hm
    change 2 ≤ Nu.card - (Nu.filter (G.Adj b)).card at hm; have hnu11 : Nu.card = 11 := hu11; omega
  have he_lo : 66 ≤ ∑ b ∈ B, (Nu.filter (G.Adj b)).card := by
    have hswap : ∑ v ∈ Nu, (B.filter (G.Adj v)).card = ∑ b ∈ B, (Nu.filter (G.Adj b)).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases h : G.Adj v b
      · have h' : G.Adj b v := h.symm; simp [h, h']
      · have h' : ¬ G.Adj b v := fun hx => h hx.symm; simp [h, h']
    rw [← hswap]
    calc 66 = ∑ _v ∈ Nu, 6 := by rw [Finset.sum_const, smul_eq_mul]; exact (show Nu.card * 6 = 66 by change (Finset.univ.filter (G.Adj u)).card * 6 = 66; rw [hu11]).symm
      _ ≤ ∑ v ∈ Nu, (B.filter (G.Adj v)).card := Finset.sum_le_sum hd_u
  have he_hi : ∑ b ∈ B, (Nu.filter (G.Adj b)).card ≤ 9 * B.card := by
    calc ∑ b ∈ B, (Nu.filter (G.Adj b)).card
        ≤ ∑ _b ∈ B, 9 := Finset.sum_le_sum hd_B_le9
      _ = 9 * B.card := by simp [Nat.mul_comm]
  have hB_ge8 : 8 ≤ B.card := by have := he_lo.trans he_hi; omega
  by_contra hlt
  have hB8 : B.card = 8 := by have hnu11 : Nu.card = 11 := hu11; omega
  -- For EVERY edge `b₁ ~ b₂` in `B`, `d(b₁) + d(b₂) ≤ 15` (since `N(b₁) ∩ N(b₂) ∩ Nu` is independent, `α ≤ 4`)!
  have hedge_sum : ∀ b₁ ∈ B, ∀ b₂ ∈ B, G.Adj b₁ b₂ →
      (Nu.filter (G.Adj b₁)).card + (Nu.filter (G.Adj b₂)).card ≤ 15 := fun b₁ _ b₂ _ h12 => by
    let I := Nu.filter (G.Adj b₁) ∩ Nu.filter (G.Adj b₂)
    have hI_le4 : I.card ≤ 4 := halpha4 u hu11 I
      (Finset.inter_subset_left.trans (Finset.filter_subset _ _))
      (fun a ha b hb hab => hK4 b₁ b₂ a b h12
        (Finset.mem_filter.mp (Finset.mem_inter.mp ha).1).2
        (Finset.mem_filter.mp (Finset.mem_inter.mp hb).1).2
        (Finset.mem_filter.mp (Finset.mem_inter.mp ha).2).2
        (Finset.mem_filter.mp (Finset.mem_inter.mp hb).2).2 hab)
    have hu_le : (Nu.filter (G.Adj b₁) ∪ Nu.filter (G.Adj b₂)).card ≤ 11 :=
      (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))).trans (by omega)
    have hiu := Finset.card_union_add_card_inter (Nu.filter (G.Adj b₁)) (Nu.filter (G.Adj b₂))
    dsimp only [I] at hI_le4; omega
  -- Split `B = H ⊔ L` where `H = {b ∈ B : d_Nu(b) ≥ 8}` (independent!).
  let H := B.filter (fun b => 8 ≤ (Nu.filter (G.Adj b)).card)
  let L := B \ H
  have hHL_sum : H.card + L.card = 8 := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun b => 8 ≤ (Nu.filter (G.Adj b)).card) B)
    change L.card + H.card = B.card at this; omega
  have hH_ind : ∀ b₁ ∈ H, ∀ b₂ ∈ H, ¬ G.Adj b₁ b₂ := fun b₁ h1 b₂ h2 h12 => by
    have hs := hedge_sum b₁ (Finset.mem_filter.mp h1).1 b₂ (Finset.mem_filter.mp h2).1 h12
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hsum_split : ∑ b ∈ B, (Nu.filter (G.Adj b)).card =
      ∑ b ∈ H, (Nu.filter (G.Adj b)).card + ∑ l ∈ L, (Nu.filter (G.Adj l)).card := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
  have hH_le : ∑ b ∈ H, (Nu.filter (G.Adj b)).card ≤ 9 * H.card := by
    calc ∑ b ∈ H, (Nu.filter (G.Adj b)).card
        ≤ ∑ _b ∈ H, 9 := Finset.sum_le_sum (fun b hb => hd_B_le9 b (Finset.mem_filter.mp hb).1)
      _ = 9 * H.card := by simp [Nat.mul_comm]
  have hL_le : ∑ l ∈ L, (Nu.filter (G.Adj l)).card ≤ 7 * L.card := by
    calc ∑ l ∈ L, (Nu.filter (G.Adj l)).card
        ≤ ∑ _l ∈ L, 7 := Finset.sum_le_sum (fun l hl => by
          have hn : ¬ (8 ≤ (Nu.filter (G.Adj l)).card) := fun h =>
            (Finset.mem_sdiff.mp hl).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hl).1, h⟩)
          omega)
      _ = 7 * L.card := by simp [Nat.mul_comm]
  have hH_ge5 : 5 ≤ H.card := by omega
  have hH_le6 : H.card ≤ 6 := by
    by_contra hgt
    obtain ⟨b, hbH⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
    have hbB : b ∈ B := (Finset.mem_filter.mp hbH).1
    have hbu : u ≠ b := fun h => (Finset.mem_sdiff.mp hbB).2 (Finset.mem_insert.mpr (Or.inl h.symm))
    have hnub : ¬ G.Adj u b := fun h => (Finset.mem_sdiff.mp hbB).2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
    obtain ⟨b₁, b₂, h1u, hn1, h2u, hn2, hb1, hb2, h12⟩ := hB_tri u b hbu hnub
    have h1B : b₁ ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h1u, hn1, Nu]⟩
    have h2B : b₂ ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h2u, hn2, Nu]⟩
    have h1L : b₁ ∈ L := Finset.mem_sdiff.mpr ⟨h1B, fun h => hH_ind b hbH b₁ h hb1⟩
    have h2L : b₂ ∈ L := Finset.mem_sdiff.mpr ⟨h2B, fun h => hH_ind b hbH b₂ h hb2⟩
    have hL2 : 2 ≤ L.card := by
      have := Finset.card_le_card (show ({b₁, b₂} : Finset (Fin n)) ⊆ L from fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
      rwa [Finset.card_pair h12.ne] at this
    omega
  by_cases hH5 : H.card = 5
  · -- Equality forces ALL `b ∈ H` to have `d = 9`, ALL `l ∈ L` to have `d = 7`, contradicting `9 + 7 = 16 > 15`!
    have hL3 : L.card = 3 := by omega
    have hH_eq : ∑ b ∈ H, (Nu.filter (G.Adj b)).card = 45 := by omega
    have hL_eq : ∑ l ∈ L, (Nu.filter (G.Adj l)).card = 21 := by omega
    obtain ⟨b, hbH⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
    have hb9 : (Nu.filter (G.Adj b)).card = 9 := by
      by_contra hne
      have hlt' : (Nu.filter (G.Adj b)).card ≤ 8 := by have := hd_B_le9 b (Finset.mem_filter.mp hbH).1; omega
      have hrest : ∑ x ∈ H.erase b, (Nu.filter (G.Adj x)).card ≤ 9 * (H.erase b).card := by
        calc ∑ x ∈ H.erase b, (Nu.filter (G.Adj x)).card
            ≤ ∑ _x ∈ H.erase b, 9 := Finset.sum_le_sum (fun x hx => hd_B_le9 x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1)
          _ = 9 * (H.erase b).card := by simp [Nat.mul_comm]
      have hsp := Finset.add_sum_erase H (fun x => (Nu.filter (G.Adj x)).card) hbH
      rw [Finset.card_erase_of_mem hbH] at hrest; omega
    have hbB := (Finset.mem_filter.mp hbH).1
    obtain ⟨b₁, _, h1u, hn1, _, _, hb1, _, _⟩ := hB_tri u b
      (fun h => (Finset.mem_sdiff.mp hbB).2 (Finset.mem_insert.mpr (Or.inl h.symm)))
      (fun h => (Finset.mem_sdiff.mp hbB).2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))))
    have h1B : b₁ ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h1u, hn1, Nu]⟩
    have h1L : b₁ ∈ L := Finset.mem_sdiff.mpr ⟨h1B, fun h => hH_ind b hbH b₁ h hb1⟩
    have h1_le6 : (Nu.filter (G.Adj b₁)).card ≤ 6 := by have := hedge_sum b hbB b₁ h1B hb1; omega
    have hLrest : ∑ x ∈ L.erase b₁, (Nu.filter (G.Adj x)).card ≤ 7 * (L.erase b₁).card := by
      calc ∑ x ∈ L.erase b₁, (Nu.filter (G.Adj x)).card
          ≤ ∑ _x ∈ L.erase b₁, 7 := Finset.sum_le_sum (fun x hx => by
            have hn : ¬ (8 ≤ (Nu.filter (G.Adj x)).card) := fun h =>
              (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hx)).2
                (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hx)).1, h⟩)
            omega)
        _ = 7 * (L.erase b₁).card := by simp [Nat.mul_comm]
    have hsp := Finset.add_sum_erase L (fun x => (Nu.filter (G.Adj x)).card) h1L
    rw [Finset.card_erase_of_mem h1L] at hLrest; omega
  · -- `H.card = 6, L.card = 2`: `l₁ ~ l₂`, EVERY `b ∈ H` hits `{l₁, l₂}` (`deg_B(b) = 2`),
    -- so `d_b = 9` and `deg_G(b) = 11` ⇒ `G[N(b)]` is `4`-regular ⇒ `l₁, l₂` hit `3` of `N(b) ∩ Nu` ⇒ `d_l ≤ 5`!
    have hH6 : H.card = 6 := by omega
    have hL2 : L.card = 2 := by omega
    obtain ⟨l₁, l₂, hl12_ne, hLeq⟩ := Finset.card_eq_two.mp hL2
    have hl1L : l₁ ∈ L := by rw [hLeq]; simp
    have hl2L : l₂ ∈ L := by rw [hLeq]; simp
    have hl1B : l₁ ∈ B := (Finset.mem_sdiff.mp hl1L).1
    have hl2B : l₂ ∈ B := (Finset.mem_sdiff.mp hl2L).1
    have hbound_l : ∀ b ∈ H, (Nu.filter (G.Adj b)).card = 9 → G.Adj b l₁ → G.Adj b l₂ → G.Adj l₁ l₂ →
        ∀ l : Fin n, l ∈ ({l₁, l₂} : Finset (Fin n)) → (Nu.filter (G.Adj l)).card ≤ 5 := by
      intro b hbH hb9 hbl1 hbl2 hl12 l hl
      have hbB : b ∈ B := (Finset.mem_filter.mp hbH).1
      have hbu : u ≠ b := fun h => (Finset.mem_sdiff.mp hbB).2 (Finset.mem_insert.mpr (Or.inl h.symm))
      have hnub : ¬ G.Adj u b := fun h => (Finset.mem_sdiff.mp hbB).2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
      have hdeg_b_11 : (Finset.univ.filter (G.Adj b)).card = 11 := by
        have hsub : Finset.univ.filter (G.Adj b) ⊆ Nu.filter (G.Adj b) ∪ {l₁, l₂} := fun z hz => by
          have hbz := (Finset.mem_filter.mp hz).2
          by_cases hzN : z ∈ Nu
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hzN, hbz⟩))
          · have hzu : z ≠ u := fun h => hnub (h ▸ hbz.symm)
            have hzB : z ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hzu, hzN]⟩
            have hzL : z ∈ L := Finset.mem_sdiff.mpr ⟨hzB, fun h => hH_ind b hbH z h hbz⟩
            rw [hLeq] at hzL; exact Finset.mem_union.mpr (Or.inr hzL)
        have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hge := hdelta11 b
        have hp : ({l₁, l₂} : Finset (Fin n)).card = 2 := Finset.card_pair hl12_ne
        omega
      have hbl : G.Adj b l := by simp only [Finset.mem_insert, Finset.mem_singleton] at hl; rcases hl with rfl | rfl <;> assumption
      have hother : ∃ l' : Fin n, l' ∈ B ∧ l' ≠ l ∧ G.Adj b l' ∧ G.Adj l l' := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl
        · exact ⟨l₂, hl2B, hl12_ne.symm, hbl2, hl12⟩
        · exact ⟨l₁, hl1B, hl12_ne, hbl1, hl12.symm⟩
      obtain ⟨l', hl'B, hll'_ne, hbl', hll'⟩ := hother
      have hcn4 := h4reg11 b hdeg_b_11 l hbl
      have hl'_in : l' ∈ Finset.univ.filter (fun z : Fin n => G.Adj b z ∧ G.Adj l z) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbl', hll'⟩
      have hl'_nN : l' ∉ Nu := fun h =>
        (Finset.mem_sdiff.mp hl'B).2 (Finset.mem_insert.mpr (Or.inr h))
      have hinter_le3 : (Nu.filter (G.Adj b) ∩ Nu.filter (G.Adj l)).card ≤ 3 := by
        have hsub : Nu.filter (G.Adj b) ∩ Nu.filter (G.Adj l) ⊆
            (Finset.univ.filter (fun z : Fin n => G.Adj b z ∧ G.Adj l z)).erase l' := fun z hz =>
          Finset.mem_erase.mpr ⟨fun h => hl'_nN (h ▸ (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).1),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2,
              (Finset.mem_filter.mp (Finset.mem_inter.mp hz).2).2⟩⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hl'_in, hcn4] at hle; exact hle
      have hdiff : (Nu.filter (G.Adj l) \ Nu.filter (G.Adj b)).card ≤ 2 := by
        have hsub : Nu.filter (G.Adj l) \ Nu.filter (G.Adj b) ⊆ Nu \ Nu.filter (G.Adj b) :=
          Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) (Subset.refl _)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hu11, hb9] at hle; exact hle
      have hsp := Finset.card_sdiff_add_card_inter (Nu.filter (G.Adj l)) (Nu.filter (G.Adj b))
      rw [Finset.inter_comm] at hsp; omega
    -- Show every `b ∈ H` has `d_b = 9` (else `∑ d_b ≤ 53 + 12 = 65 < 66`!) and lies in `{b, l₁, l₂}` triangle!
    have hex_b9 : ∃ b ∈ H, (Nu.filter (G.Adj b)).card = 9 := by
      by_contra hno; push Not at hno
      have hH_le48 : ∑ b ∈ H, (Nu.filter (G.Adj b)).card ≤ 48 := by
        calc ∑ b ∈ H, (Nu.filter (G.Adj b)).card
            ≤ ∑ _b ∈ H, 8 := Finset.sum_le_sum (fun b hb => by
              have h1 := hd_B_le9 b (Finset.mem_filter.mp hb).1; have h2 := hno b hb; omega)
          _ = 48 := by simp [hH6]
      omega
    obtain ⟨b0, hb0H, hb09⟩ := hex_b9
    have hb0B := (Finset.mem_filter.mp hb0H).1
    obtain ⟨b₁, b₂, h1u, hn1, h2u, hn2, hb1, hb2, h12⟩ := hB_tri u b0
      (fun h => (Finset.mem_sdiff.mp hb0B).2 (Finset.mem_insert.mpr (Or.inl h.symm)))
      (fun h => (Finset.mem_sdiff.mp hb0B).2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))))
    have h1L : b₁ ∈ L := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h1u, hn1, Nu]⟩,
      fun h => hH_ind b0 hb0H b₁ h hb1⟩
    have h2L : b₂ ∈ L := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h2u, hn2, Nu]⟩,
      fun h => hH_ind b0 hb0H b₂ h hb2⟩
    have hp_eq : ({b₁, b₂} : Finset (Fin n)) = {l₁, l₂} :=
      Finset.eq_of_subset_of_card_le
        (fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                        rw [← hLeq]; rcases hx with rfl | rfl <;> assumption)
        (by rw [Finset.card_pair h12.ne, Finset.card_pair hl12_ne])
    have hl1_in_p : l₁ ∈ ({b₁, b₂} : Finset (Fin n)) := by rw [hp_eq]; simp
    have hl2_in_p : l₂ ∈ ({b₁, b₂} : Finset (Fin n)) := by rw [hp_eq]; simp
    have hb0l1 : G.Adj b0 l₁ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl1_in_p; rcases hl1_in_p with rfl | rfl <;> assumption
    have hb0l2 : G.Adj b0 l₂ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl2_in_p; rcases hl2_in_p with rfl | rfl <;> assumption
    have hl12 : G.Adj l₁ l₂ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl1_in_p hl2_in_p
      rcases hl1_in_p with rfl | rfl <;> rcases hl2_in_p with rfl | rfl
      · exact absurd rfl hl12_ne
      · exact h12
      · exact h12.symm
      · exact absurd rfl hl12_ne
    have hL_le10 : ∑ l ∈ L, (Nu.filter (G.Adj l)).card ≤ 10 := by
      calc ∑ l ∈ L, (Nu.filter (G.Adj l)).card
          ≤ ∑ _l ∈ L, 5 := Finset.sum_le_sum (fun l hl => hbound_l b0 hb0H hb09 hb0l1 hb0l2 hl12 l (hLeq ▸ hl))
        _ = 10 := by simp [hL2]
    omega

/-- **Theorem 3 (`dc_K4_free_k6_deg_ge12_n_ge_20`)** (All `n ∈ ℕ`!):
In ANY `K_4`-free `6`-chromatic double-critical graph `G` with `δ(G) ≥ 12` (using
Andrásfai–Erdős–Sós + `part_card_ge_k` from File #78, `|N(u) \ N(b)| ≥ 2` from File #38,
and `δ(G[B(u)]) ≥ 2` from File #39), **`n ≥ 20`**! -/
theorem dc_K4_free_k6_deg_ge12_n_ge_20 {n : ℕ} (G : SimpleGraph (Fin n))
    (hK4 : ∀ a b c d : Fin n, G.Adj a b → G.Adj a c → G.Adj a d →
      G.Adj b c → G.Adj b d → ¬ G.Adj c d)
    (hdelta : ∀ x : Fin n, 12 ≤ (Finset.univ.filter (G.Adj x)).card)
    (hmiss2 : ∀ x b : Fin n, x ≠ b → ¬ G.Adj x b →
      2 ≤ ((Finset.univ.filter (G.Adj x)) \ (Finset.univ.filter (G.Adj b))).card)
    (hB_edge : ∀ x : Fin n, ∃ b₁ b₂ : Fin n, b₁ ≠ x ∧ ¬ G.Adj x b₁ ∧ b₂ ≠ x ∧ ¬ G.Adj x b₂ ∧ G.Adj b₁ b₂)
    (hAES : ∀ (Nu : Finset (Fin n)) (d : ℕ),
      (∀ x ∈ Nu, ∀ y ∈ Nu, ∀ z ∈ Nu, G.Adj x y → G.Adj x z → ¬ G.Adj y z) →
      (∀ v ∈ Nu, d ≤ (Nu.filter (G.Adj v)).card) →
      2 * Nu.card < 5 * d →
      ∃ A B : Finset (Fin n), Disjoint A B ∧ A ∪ B = Nu ∧
        (∀ a₁ ∈ A, ∀ a₂ ∈ A, ¬ G.Adj a₁ a₂) ∧ (∀ b₁ ∈ B, ∀ b₂ ∈ B, ¬ G.Adj b₁ b₂))
    (hpart6 : ∀ (u : Fin n) (A B : Finset (Fin n)),
      Disjoint A B → A ∪ B = Finset.univ.filter (G.Adj u) →
      (∀ a₁ ∈ A, ∀ a₂ ∈ A, ¬ G.Adj a₁ a₂) → (∀ b₁ ∈ B, ∀ b₂ ∈ B, ¬ G.Adj b₁ b₂) →
      6 ≤ A.card ∧ 6 ≤ B.card)
    (hnonempty : Nonempty (Fin n)) :
    20 ≤ n := by
  by_contra hlt
  have hmin_ex : ∃ u : Fin n, ∀ x : Fin n,
      (Finset.univ.filter (G.Adj u)).card ≤ (Finset.univ.filter (G.Adj x)).card := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
    obtain ⟨u, _, hu⟩ := Finset.exists_min_image Finset.univ (fun x : Fin n => (Finset.univ.filter (G.Adj x)).card) hne
    exact ⟨u, fun x => hu x (Finset.mem_univ x)⟩
  obtain ⟨u, hmin⟩ := hmin_ex
  let Nu := Finset.univ.filter (G.Adj u)
  let B := Finset.univ \ insert u Nu
  have hδ_ge12 : 12 ≤ Nu.card := hdelta u
  have hpart : Nu.card + B.card + 1 = n := by
    have hnu : u ∉ Nu := by simp [Nu]
    have h1 := Finset.card_sdiff_of_subset (Finset.subset_univ (insert u Nu))
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem hnu] at h1
    have hle : Nu.card + 1 ≤ n := by
      have := Finset.card_le_card (Finset.subset_univ (insert u Nu))
      rwa [Finset.card_insert_of_notMem hnu, Finset.card_univ, Fintype.card_fin] at this
    change Nu.card + (Finset.univ \ insert u Nu).card + 1 = n; omega
  have hd_Nu : ∀ v ∈ Nu, Nu.card - 1 - B.card ≤ (Nu.filter (G.Adj v)).card := fun v hv => by
    have hsub : Finset.univ.filter (G.Adj v) ⊆ insert u (Nu.filter (G.Adj v) ∪ B) := fun z hz => by
      have hvz := (Finset.mem_filter.mp hz).2
      by_cases hzu : z = u; · exact Finset.mem_insert.mpr (Or.inl hzu)
      by_cases hzN : z ∈ Nu
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hzN, hvz⟩))))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hzu, hzN]⟩))))
    have hle := (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ (Finset.card_union_le _ _)))
    have hmin_v := hmin v
    change Nu.card ≤ (Finset.univ.filter (G.Adj v)).card at hmin_v
    omega
  have hd_le_B : ∀ v ∈ Nu, (Nu.filter (G.Adj v)).card + (B.filter (G.Adj v)).card + 1 ≥ Nu.card := fun v _ => by
    have hsub : Finset.univ.filter (G.Adj v) ⊆ insert u (Nu.filter (G.Adj v) ∪ B.filter (G.Adj v)) := fun z hz => by
      have hvz := (Finset.mem_filter.mp hz).2
      by_cases hzu : z = u; · exact Finset.mem_insert.mpr (Or.inl hzu)
      by_cases hzN : z ∈ Nu
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hzN, hvz⟩))))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr
          (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hzu, hzN]⟩, hvz⟩))))
    have hle := (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ (Finset.card_union_le _ _)))
    have hmin_v := hmin v
    change Nu.card ≤ (Finset.univ.filter (G.Adj v)).card at hmin_v
    omega
  have hNu_tf : ∀ x ∈ Nu, ∀ y ∈ Nu, ∀ z ∈ Nu, G.Adj x y → G.Adj x z → ¬ G.Adj y z := fun x hx y hy z hz hxy hxz hyz =>
    hK4 u x y z (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2 hxy hxz hyz
  have hB_le6 : B.card ≤ 6 := by omega
  have hAES_cond : 2 * Nu.card < 5 * (Nu.card - 1 - B.card) := by omega
  obtain ⟨A, B', hdAB', huAB', hAi, hB'i⟩ := hAES Nu (Nu.card - 1 - B.card) hNu_tf hd_Nu hAES_cond
  obtain ⟨hA6, hB'6⟩ := hpart6 u A B' hdAB' huAB' hAi hB'i
  have hAB_sum : A.card + B'.card = Nu.card := by
    rw [← Finset.card_union_of_disjoint hdAB', huAB']
  -- If `δ ≥ 13`: `2δ - 19 ≤ min(|A|, |B'|) ≤ δ / 2`, impossible!
  by_cases h13 : 13 ≤ Nu.card
  · have hdeg_le_part : ∀ (P Q : Finset (Fin n)), Disjoint P Q → P ∪ Q = Nu →
        (∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y) → ∀ x ∈ P, (Nu.filter (G.Adj x)).card ≤ Q.card :=
      fun P Q _ hPQ hPi x hx => Finset.card_le_card (fun z hz => by
        obtain ⟨hzN, hxz⟩ := Finset.mem_filter.mp hz
        rw [← hPQ] at hzN
        rcases Finset.mem_union.mp hzN with hzP | hzQ
        · exact (hPi x hx z hzP hxz).elim
        · exact hzQ)
    by_cases hAB_le : B'.card ≤ A.card
    · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      have h1 := hd_Nu a (by rw [← huAB']; exact Finset.mem_union.mpr (Or.inl ha))
      have h2 := hdeg_le_part A B' hdAB' huAB' hAi a ha
      omega
    · obtain ⟨b', hb'⟩ := Finset.card_pos.mp (by omega : 0 < B'.card)
      have h1 := hd_Nu b' (by rw [← huAB']; exact Finset.mem_union.mpr (Or.inr hb'))
      have h2 := hdeg_le_part B' A hdAB'.symm (by rw [Finset.union_comm, huAB']) hB'i b' hb'
      omega
  -- Now `δ = 12`, `A.card = B'.card = 6`, `B.card ≤ 6`!
  have hδ12 : Nu.card = 12 := by omega
  have hA_eq6 : A.card = 6 := by omega
  have hB'_eq6 : B'.card = 6 := by omega
  have hd_Nu_ge5 : ∀ v ∈ Nu, 5 ≤ (Nu.filter (G.Adj v)).card := fun v hv => by have := hd_Nu v hv; omega
  have hd_Nu_le6 : ∀ v ∈ Nu, (Nu.filter (G.Adj v)).card ≤ 6 := fun v hv => by
    rw [← huAB'] at hv
    rcases Finset.mem_union.mp hv with hA | hB'
    · have hsub : Nu.filter (G.Adj v) ⊆ B' := fun z hz => by
        obtain ⟨hzN, hvz⟩ := Finset.mem_filter.mp hz; rw [← huAB'] at hzN
        rcases Finset.mem_union.mp hzN with h1 | h2
        · exact (hAi v hA z h1 hvz).elim
        · exact h2
      exact (Finset.card_le_card hsub).trans (by omega)
    · have hsub : Nu.filter (G.Adj v) ⊆ A := fun z hz => by
        obtain ⟨hzN, hvz⟩ := Finset.mem_filter.mp hz; rw [← huAB'] at hzN
        rcases Finset.mem_union.mp hzN with h1 | h2
        · exact h1
        · exact (hB'i v hB' z h2 hvz).elim
      exact (Finset.card_le_card hsub).trans (by omega)
  have hd_B_v_ge5 : ∀ v ∈ Nu, 5 ≤ (B.filter (G.Adj v)).card := fun v hv => by
    have h1 := hd_le_B v hv; have h2 := hd_Nu_le6 v hv; omega
  have hd_b_le10 : ∀ b ∈ B, (Nu.filter (G.Adj b)).card ≤ 10 := fun b hb => by
    have hbu : u ≠ b := fun h => (Finset.mem_sdiff.mp hb).2 (Finset.mem_insert.mpr (Or.inl h.symm))
    have hnub : ¬ G.Adj u b := fun h => (Finset.mem_sdiff.mp hb).2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
    have hm := hmiss2 u b hbu hnub
    have heq : Nu \ Finset.univ.filter (G.Adj b) = Nu \ Nu.filter (G.Adj b) := by ext z; simp [Nu]; tauto
    rw [heq, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at hm; omega
  have he_lo : 60 ≤ ∑ b ∈ B, (Nu.filter (G.Adj b)).card := by
    have hswap : ∑ v ∈ Nu, (B.filter (G.Adj v)).card = ∑ b ∈ B, (Nu.filter (G.Adj b)).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases h : G.Adj v b
      · have h' : G.Adj b v := h.symm; simp [h, h']
      · have h' : ¬ G.Adj b v := fun hx => h hx.symm; simp [h, h']
    rw [← hswap]
    calc 60 = ∑ _v ∈ Nu, 5 := by simp [hδ12]
      _ ≤ ∑ v ∈ Nu, (B.filter (G.Adj v)).card := Finset.sum_le_sum hd_B_v_ge5
  have he_hi : ∑ b ∈ B, (Nu.filter (G.Adj b)).card ≤ 10 * B.card := by
    calc ∑ b ∈ B, (Nu.filter (G.Adj b)).card
        ≤ ∑ _b ∈ B, 10 := Finset.sum_le_sum hd_b_le10
      _ = 10 * B.card := by simp [Nat.mul_comm]
  have hB6 : B.card = 6 := by omega
  have he_eq60 : ∑ b ∈ B, (Nu.filter (G.Adj b)).card = 60 := by omega
  -- Equality forces EVERY `b ∈ B` to have `d_Nu(b) = 10`!
  have hd_b_eq10 : ∀ b ∈ B, (Nu.filter (G.Adj b)).card = 10 := fun b hb => by
    by_contra hne
    have hlt' : (Nu.filter (G.Adj b)).card ≤ 9 := by have := hd_b_le10 b hb; omega
    have hrest : ∑ x ∈ B.erase b, (Nu.filter (G.Adj x)).card ≤ 10 * (B.erase b).card := by
      calc ∑ x ∈ B.erase b, (Nu.filter (G.Adj x)).card
          ≤ ∑ _x ∈ B.erase b, 10 := Finset.sum_le_sum (fun x hx => hd_b_le10 x (Finset.mem_of_mem_erase hx))
        _ = 10 * (B.erase b).card := by simp [Nat.mul_comm]
    have hsp := Finset.add_sum_erase B (fun x => (Nu.filter (G.Adj x)).card) hb
    rw [Finset.card_erase_of_mem hb] at hrest; omega
  -- Pick ANY edge `b₁ ~ b₂` in `B`: `|N(b₁) ∩ N(b₂) ∩ Nu| ≥ 8 > 6 = α(G[Nu])`, forcing a `K_4`!
  obtain ⟨b₁, b₂, h1u, hn1, h2u, hn2, hb12⟩ := hB_edge u
  have hb1B : b₁ ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h1u, hn1, Nu]⟩
  have hb2B : b₂ ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h2u, hn2, Nu]⟩
  let I := Nu.filter (G.Adj b₁) ∩ Nu.filter (G.Adj b₂)
  have hI_ge8 : 8 ≤ I.card := by
    have hiu := Finset.card_union_add_card_inter (Nu.filter (G.Adj b₁)) (Nu.filter (G.Adj b₂))
    have hu_le : (Nu.filter (G.Adj b₁) ∪ Nu.filter (G.Adj b₂)).card ≤ 12 :=
      (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))).trans (by omega)
    have h1 := hd_b_eq10 b₁ hb1B; have h2 := hd_b_eq10 b₂ hb2B; dsimp only [I]; omega
  have hI_ind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := fun x hx y hy hxy =>
    hK4 b₁ b₂ x y hb12
      (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2
      (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).2
      (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
      (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2 hxy
  have hIA_pos : 0 < (I ∩ A).card := by
    have h1 : I ∩ A ∪ I ∩ B' = I := by
      ext z; simp only [Finset.mem_union, Finset.mem_inter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hz; have hzN : z ∈ Nu := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).1
        rw [← huAB'] at hzN; rcases Finset.mem_union.mp hzN with h | h
        · exact Or.inl ⟨hz, h⟩
        · exact Or.inr ⟨hz, h⟩
    have h2 : (I ∩ B').card ≤ 6 := (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
    have h3 : I.card ≤ (I ∩ A).card + (I ∩ B').card := calc I.card = (I ∩ A ∪ I ∩ B').card := by rw [h1]
      _ ≤ (I ∩ A).card + (I ∩ B').card := Finset.card_union_le _ _
    omega
  have hIB'_ge2 : 2 ≤ (I ∩ B').card := by
    have h1 : I ∩ A ∪ I ∩ B' = I := by
      ext z; simp only [Finset.mem_union, Finset.mem_inter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hz; have hzN : z ∈ Nu := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).1
        rw [← huAB'] at hzN; rcases Finset.mem_union.mp hzN with h | h
        · exact Or.inl ⟨hz, h⟩
        · exact Or.inr ⟨hz, h⟩
    have h2 : (I ∩ A).card ≤ 6 := (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
    have h3 : I.card ≤ (I ∩ A).card + (I ∩ B').card := calc I.card = (I ∩ A ∪ I ∩ B').card := by rw [h1]
      _ ≤ (I ∩ A).card + (I ∩ B').card := Finset.card_union_le _ _
    omega
  obtain ⟨a0, ha0⟩ := Finset.card_pos.mp hIA_pos
  have ha0I := (Finset.mem_inter.mp ha0).1
  have ha0A := (Finset.mem_inter.mp ha0).2
  have ha0_miss : (B'.filter (G.Adj a0)).card ≤ 4 := by
    have hsub : B'.filter (G.Adj a0) ⊆ B' \ (I ∩ B') := fun z hz =>
      Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hz).1, fun h => hI_ind a0 ha0I z (Finset.mem_inter.mp h).1 (Finset.mem_filter.mp hz).2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hB'_eq6] at hle; omega
  have ha0_eq : Nu.filter (G.Adj a0) = B'.filter (G.Adj a0) := by
    ext z; simp only [Finset.mem_filter]; constructor
    · rintro ⟨hzN, h⟩; rw [← huAB'] at hzN; rcases Finset.mem_union.mp hzN with hA | hB'
      · exact (hAi a0 ha0A z hA h).elim
      · exact ⟨hB', h⟩
    · rintro ⟨hzB', h⟩; exact ⟨by rw [← huAB']; exact Finset.mem_union.mpr (Or.inr hzB'), h⟩
  have h5 := hd_Nu_ge5 a0 (by rw [← huAB']; exact Finset.mem_union.mpr (Or.inl ha0A))
  rw [ha0_eq] at h5; omega

end Erdos628K4FreeK6N20
