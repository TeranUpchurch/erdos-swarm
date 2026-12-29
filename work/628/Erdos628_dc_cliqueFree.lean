import Mathlib

-- Standalone theorem for ALL k ≥ 4 in the Erdős 628 double-critical branch:
-- Every K_k-free, k-chromatic, double-critical graph is K_{k-1}-free!
-- For k = 5, this immediately gives: G is K_4-free, every N(u) ∩ N(v) is independent,
-- and every neighborhood G[N(u)] is triangle-free!

namespace Erdos628DCCliqueFree

open SimpleGraph
open scoped Classical

/-- **Theorem (`double_critical_cliqueFree_pred`)**:
Let `k ≥ 2` and let `G` be a `K_k`-free graph on `Fin n` with `χ(G) = k` such that deleting
any edge leaves a `(k - 2)`-colorable graph. Then `G` is `K_{k - 1}`-free. -/
theorem double_critical_cliqueFree_pred {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hχ : G.chromaticNumber = (k : ℕ∞))
    (hfree : G.CliqueFree k)
    (hdbl : ∀ {u v : Fin n}, G.Adj u v → (G.induce ({u, v} : Set (Fin n))ᶜ).Colorable (k - 2)) :
    G.CliqueFree (k - 1) := by
  intro Q hQ
  have hQcl : G.IsClique (Q : Set (Fin n)) := hQ.1
  have hQcard : Q.card = k - 1 := hQ.2
  -- Case 1: there is an edge `uv` outside `Q`.
  -- Then `Q` is a `(k - 1)`-clique inside `G - u - v`, contradicting `(k - 2)`-colorability.
  by_cases hedge : ∃ u v : Fin n, u ∉ Q ∧ v ∉ Q ∧ G.Adj u v
  · obtain ⟨u, v, huQ, hvQ, huv⟩ := hedge
    obtain ⟨c⟩ := hdbl huv
    have hsub : ∀ q ∈ Q, q ∈ ({u, v} : Set (Fin n))ᶜ := by
      intro q hq hquv
      rcases hquv with rfl | rfl
      · exact huQ hq
      · exact hvQ hq
    let f : Q → Fin (k - 2) := fun q => c ⟨q.1, hsub q.1 q.2⟩
    have hf_inj : Function.Injective f := by
      intro q1 q2 heq
      by_contra hne
      have hval_ne : q1.1 ≠ q2.1 := fun h => hne (Subtype.ext h)
      exact c.valid (show (G.induce ({u, v} : Set (Fin n))ᶜ).Adj ⟨q1.1, hsub q1.1 q1.2⟩ ⟨q2.1, hsub q2.1 q2.2⟩ from hQcl q1.2 q2.2 hval_ne) heq
    have hle : Fintype.card Q ≤ Fintype.card (Fin (k - 2)) :=
      Fintype.card_le_of_injective f hf_inj
    simp only [Fintype.card_coe, hQcard, Fintype.card_fin] at hle
    omega
  -- Case 2: `Qᶜ` is an independent set.
  -- Fix a bijection `e : Q ≃ Fin (k - 1)` and color each `x ∉ Q` with some non-neighbor in `Q`.
  · push Not at hedge
    have hnot_col : ¬ G.Colorable (k - 1) := by
      intro hcol
      have hle := hcol.chromaticNumber_le
      rw [hχ] at hle
      have hle' : k ≤ k - 1 := by exact_mod_cast hle
      omega
    have hmiss : ∀ x : Fin n, x ∉ Q → ∃ q ∈ Q, ¬ G.Adj x q := by
      intro x hxQ
      by_contra hall
      push Not at hall
      have hcl' : G.IsClique ((insert x Q : Finset (Fin n)) : Set (Fin n)) := by
        intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact absurd rfl hab
        · exact hall b hb
        · exact (hall a ha).symm
        · exact hQcl ha hb hab
      have hcard' : (insert x Q).card = k := by
        rw [Finset.card_insert_of_notMem hxQ, hQcard]
        omega
      exact hfree (insert x Q) ⟨hcl', hcard'⟩
    let e : Q ≃ Fin (k - 1) := (Fintype.equivFin Q).trans (finCongr (by simp [hQcard]))
    let col : Fin n → Fin (k - 1) := fun x =>
      if hx : x ∈ Q then e ⟨x, hx⟩
      else e ⟨Classical.choose (hmiss x hx), (Classical.choose_spec (hmiss x hx)).1⟩
    apply hnot_col
    refine ⟨Coloring.mk col ?_⟩
    intro a b hab
    by_cases ha : a ∈ Q
    · by_cases hb : b ∈ Q
      · simp only [col, dif_pos ha, dif_pos hb]
        intro he
        exact hab.ne (congrArg Subtype.val (e.injective he))
      · simp only [col, dif_pos ha, dif_neg hb]
        intro he
        have hsub : (⟨a, ha⟩ : Q) = ⟨Classical.choose (hmiss b hb),
            (Classical.choose_spec (hmiss b hb)).1⟩ := e.injective he
        have hval : a = Classical.choose (hmiss b hb) := congrArg Subtype.val hsub
        exact (Classical.choose_spec (hmiss b hb)).2 (hval ▸ hab.symm)
    · by_cases hb : b ∈ Q
      · simp only [col, dif_neg ha, dif_pos hb]
        intro he
        have hsub : (⟨Classical.choose (hmiss a ha),
            (Classical.choose_spec (hmiss a ha)).1⟩ : Q) = ⟨b, hb⟩ := e.injective he
        have hval : Classical.choose (hmiss a ha) = b := congrArg Subtype.val hsub
        exact (Classical.choose_spec (hmiss a ha)).2 (hval.symm ▸ hab)
      · exact absurd hab (hedge a b ha hb)

/-- **Corollary (`k = 5` is `K_4`-free)**: Every `K_5`-free, `5`-chromatic, double-critical
graph is `K_4`-free. -/
theorem k5_cliqueFree_four {n : ℕ} (G : SimpleGraph (Fin n))
    (hχ : G.chromaticNumber = (5 : ℕ∞))
    (hfree : G.CliqueFree 5)
    (hdbl : ∀ {u v : Fin n}, G.Adj u v → (G.induce ({u, v} : Set (Fin n))ᶜ).Colorable 3) :
    G.CliqueFree 4 :=
  double_critical_cliqueFree_pred (by norm_num) G hχ hfree hdbl

/-- **Corollary (`k = 5` common neighborhoods are independent)**:
For every edge `uv`, no two vertices in `N(u) ∩ N(v)` are adjacent. -/
theorem k5_common_nbr_indep {n : ℕ} (G : SimpleGraph (Fin n))
    (hχ : G.chromaticNumber = (5 : ℕ∞))
    (hfree : G.CliqueFree 5)
    (hdbl : ∀ {u v : Fin n}, G.Adj u v → (G.induce ({u, v} : Set (Fin n))ᶜ).Colorable 3)
    {u v x y : Fin n} (huv : G.Adj u v)
    (hux : G.Adj u x) (hvx : G.Adj v x)
    (huy : G.Adj u y) (hvy : G.Adj v y) :
    ¬ G.Adj x y := by
  intro hxy
  have hfree4 := k5_cliqueFree_four G hχ hfree hdbl
  have hcl : G.IsClique ({u, v, x, y} : Set (Fin n)) := by
    intro a ha b hb hab
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl
    all_goals try exact absurd rfl hab
    · exact huv
    · exact hux
    · exact huy
    · exact huv.symm
    · exact hvx
    · exact hvy
    · exact hux.symm
    · exact hvx.symm
    · exact hxy
    · exact huy.symm
    · exact hvy.symm
    · exact hxy.symm
  have hcard : ({u, v, x, y} : Finset (Fin n)).card = 4 := by
    simp [huv.ne, hux.ne, huy.ne, hvx.ne, hvy.ne, hxy.ne]
  exact hfree4 {u, v, x, y} ⟨by simpa using hcl, hcard⟩

/-- **Corollary (`k = 5` neighborhoods are triangle-free)**:
For every vertex `u`, `G[N(u)]` contains no triangle. -/
theorem k5_nbr_triangle_free {n : ℕ} (G : SimpleGraph (Fin n))
    (hχ : G.chromaticNumber = (5 : ℕ∞))
    (hfree : G.CliqueFree 5)
    (hdbl : ∀ {u v : Fin n}, G.Adj u v → (G.induce ({u, v} : Set (Fin n))ᶜ).Colorable 3)
    {u a b c : Fin n}
    (hua : G.Adj u a) (hub : G.Adj u b) (huc : G.Adj u c)
    (hab : G.Adj a b) (hac : G.Adj a c) :
    ¬ G.Adj b c :=
  k5_common_nbr_indep G hχ hfree hdbl hua hub hab huc hac

end Erdos628DCCliqueFree
