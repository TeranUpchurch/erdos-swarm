import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Source: proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H1.R1.H1.lean (lefttosolve2/open-math-agents main)
-- Credit: @chaselario for ScaledInverse (c = 1); generalized here to arbitrary c > 0 with deriv H 0 = 0 and root-sum identity.

open Polynomial Complex MeasureTheory Set Metric Filter Topology Finset
open scoped ContDiff

noncomputable section

namespace ScaledInverseC

private def family (q : ℂ[X]) (z : ℂ × ℂ) := (z.1, (q.scaleRoots z.1).eval z.2)

private lemma smooth_family (q : ℂ[X]) : ContDiff ℂ 1 (family q) := by
  have he : family q = fun z : ℂ × ℂ => (z.1,
      ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * z.1 ^ (q.natDegree - i) * z.2 ^ i) := by
    funext z
    simp only [family, ← coeff_scaleRoots]
    rw [← eval_eq_sum_range' (show (q.scaleRoots z.1).natDegree < q.natDegree + 1 by
      rw [natDegree_scaleRoots]; omega)]
  rw [he]
  fun_prop

private lemma prod_gt {B : ℝ} (hb : 1 ≤ B) (y : ℂ) (m : Multiset ℂ)
    (h : ∀ r ∈ m, B < ‖y - r‖) : m = 0 ∨ B < ‖(m.map (fun r => y - r)).prod‖ := by
  induction m using Multiset.induction_on with
  | empty => exact Or.inl rfl
  | cons a m ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have hm : 1 ≤ ‖(m.map (fun r => y - r)).prod‖ := by
      rcases ih (fun r hr => h r (Multiset.mem_cons_of_mem hr)) with h0 | ht
      · simp [h0]
      · exact hb.trans ht.le
    right
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact ha.trans_le (le_mul_of_one_le_right (norm_nonneg _) hm)

private lemma proper_family {q : ℂ[X]} (hm : q.Monic) (hd : 0 < q.natDegree) :
    IsProperMap (family q) := by
  classical
  have hcont := (smooth_family q).continuous
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hcont, ?_⟩
  intro K hK
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn (f := id) continuousOn_id
  obtain ⟨C₀, hC₀⟩ := q.roots.toFinset.finite_toSet.isCompact.exists_bound_of_continuousOn
    (f := id) continuousOn_id
  let B := max 1 B₀
  let C₀' := max 0 C₀
  have hb : 1 ≤ B := le_max_left _ _
  have hb' : 0 ≤ B := zero_le_one.trans hb
  have hc : 0 ≤ C₀' := le_max_left _ _
  refine isCompact_iff_isClosed_bounded.mpr ⟨hK.isClosed.preimage hcont,
    (isBounded_iff_forall_norm_le).mpr ⟨B + B * C₀', ?_⟩⟩
  rintro ⟨t, y⟩ ht
  have hpair : ‖family q (t, y)‖ ≤ B := (hB₀ _ ht).trans (le_max_right _ _)
  rw [Prod.norm_def] at hpair
  have ht' : ‖t‖ ≤ B := (max_le_iff.mp hpair).1
  have hy : ‖(q.scaleRoots t).eval y‖ ≤ B := (max_le_iff.mp hpair).2
  rw [Prod.norm_def]
  refine max_le (ht'.trans (le_add_of_nonneg_right (mul_nonneg hb' hc))) ?_
  change ‖y‖ ≤ _
  by_contra! h
  have hbnd : ∀ a ∈ (q.scaleRoots t).roots, ‖a‖ ≤ B * C₀' := by
    intro a ha
    by_cases ht0 : t = 0
    · have hz := (mem_roots ((monic_scaleRoots_iff t).mpr hm).ne_zero).mp ha
      have hpow : a ^ q.natDegree = 0 := by
        simpa [ht0, hm.leadingCoeff, Polynomial.IsRoot] using hz
      rw [eq_zero_of_pow_eq_zero hpow, norm_zero]
      exact mul_nonneg hb' hc
    rw [roots_scaleRoots q (isUnit_iff_ne_zero.mpr ht0)] at ha
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ha
    rw [norm_mul]
    exact mul_le_mul ht' ((hC₀ _ (Multiset.mem_toFinset.mpr hr)).trans
       (le_max_right _ _)) (norm_nonneg _) hb'
  have hgt : ∀ a ∈ (q.scaleRoots t).roots, B < ‖y - a‖ := by
    intro a ha
    linarith [norm_sub_norm_le y a, hbnd a ha]
  rcases prod_gt hb y _ hgt with h0 | h1
  · have he := (IsAlgClosed.splits (q.scaleRoots t)).natDegree_eq_card_roots
    rw [natDegree_scaleRoots, h0, Multiset.card_zero] at he
    exact hd.ne' he
  · rw [← (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic
      ((monic_scaleRoots_iff t).mpr hm)] at h1
    exact (not_lt.mpr hy) h1

private lemma radius_pow_eq {n : ℕ} (hd : 0 < n) {c : ℝ} (hc : 0 < c) :
    (c ^ (-(1 / (n : ℝ)))) ^ n = c⁻¹ := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
  have he : -(1 / (n : ℝ)) * (n : ℝ) = -1 := by field_simp [hn]
  rw [he, Real.rpow_neg_one]

private lemma vertical {q : ℂ[X]} {c : ℝ} (hc : 0 < c) (hm : q.Monic) (hd : 0 < q.natDegree)
    (hu : ∀ z, q.derivative.IsRoot z → ‖q.eval z‖ ≤ c)
    {t y : ℂ} (ht : ‖t‖ < c ^ (-(1 / (q.natDegree : ℝ)))) (hy : (q.scaleRoots t).eval y = 1) :
    (q.scaleRoots t).derivative.eval y ≠ 0 := by
  by_cases h : t = 0
  · subst t
    rw [scaleRoots_zero, hm.leadingCoeff, one_smul] at hy ⊢
    have hy0 : y ≠ 0 := by
      intro h0
      simp [h0, zero_pow hd.ne'] at hy
    simp [derivative_X_pow, hd.ne', hy0]
  let x := y / t
  have he : t * x = y := mul_div_cancel₀ y h
  have hv : t ^ q.natDegree * q.eval x = 1 := by
    rw [← scaleRoots_eval_mul, he, hy]
  have hn : q.derivative.eval x ≠ 0 := by
    intro hx
    have h' := congrArg norm hv
    rw [norm_mul, norm_pow, norm_one] at h'
    have hpow : ‖t‖ ^ q.natDegree < c⁻¹ := by
      calc ‖t‖ ^ q.natDegree
          < (c ^ (-(1 / (q.natDegree : ℝ)))) ^ q.natDegree :=
              pow_lt_pow_left₀ ht (norm_nonneg t) hd.ne'
        _ = c⁻¹ := radius_pow_eq hd hc
    have hlt : ‖t‖ ^ q.natDegree * ‖q.eval x‖ < 1 := by
      calc ‖t‖ ^ q.natDegree * ‖q.eval x‖
          ≤ ‖t‖ ^ q.natDegree * c :=
              mul_le_mul_of_nonneg_left (hu x hx) (pow_nonneg (norm_nonneg t) _)
        _ < c⁻¹ * c := mul_lt_mul_of_pos_right hpow hc
        _ = 1 := inv_mul_cancel₀ hc.ne'
    linarith
  have hd₁ := ((q.scaleRoots t).hasDerivAt (t * x)).comp x ((hasDerivAt_id' x).const_mul t)
  have hd₂ := (q.hasDerivAt x).const_mul (t ^ q.natDegree)
  have he' : (fun z => (q.scaleRoots t).eval (t * z)) = fun z => t ^ q.natDegree * q.eval z :=
    funext (fun z => scaleRoots_eval_mul q z t)
  have h' := hd₁.unique (he'.symm ▸ hd₂)
  rw [he] at h'
  intro h0
  rw [h0, zero_mul] at h'
  exact (mul_ne_zero (pow_ne_zero _ h) hn) h'.symm

private lemma regular_family {q : ℂ[X]} {c : ℝ} (hc : 0 < c) (hm : q.Monic) (hd : 0 < q.natDegree)
    (hu : ∀ z, q.derivative.IsRoot z → ‖q.eval z‖ ≤ c)
    (a : ℂ × ℂ) (ht : ‖a.1‖ < c ^ (-(1 / (q.natDegree : ℝ))))
    (hy : (q.scaleRoots a.1).eval a.2 = 1) :
    ∃ e : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ),
      HasStrictFDerivAt (family q) (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) a := by
  let L := fderiv ℂ (family q) a
  have hl : HasStrictFDerivAt (family q) L a :=
    (smooth_family q).contDiffAt.hasStrictFDerivAt (by norm_num)
  have hf : (ContinuousLinearMap.fst ℂ ℂ ℂ).comp L = ContinuousLinearMap.fst ℂ ℂ ℂ :=
    ((hasFDerivAt_fst (𝕜 := ℂ) (p := family q a)).comp a hl.hasFDerivAt).unique
      (hasFDerivAt_fst (p := a))
  have hv : L (0, 1) = (0, (q.scaleRoots a.1).derivative.eval a.2) := by
    have hline := (hasDerivAt_const a.2 a.1).prodMk (hasDerivAt_id' a.2)
    exact (HasFDerivAt.comp_hasDerivAt (l := family q) (l' := L) a.2 hl.hasFDerivAt hline).unique
      ((hasDerivAt_const a.2 a.1).prodMk ((q.scaleRoots a.1).hasDerivAt a.2))
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro z hz
    have h1 : z.1 = 0 := calc
      z.1 = (L z).1 := (congrArg (fun M : (ℂ × ℂ) →L[ℂ] ℂ => M z) hf).symm
      _ = 0 := by rw [hz]; rfl
    have h2 : z = z.2 • ((0, 1) : ℂ × ℂ) := by ext <;> simp [h1]
    rw [h2, map_smul, hv] at hz
    have h3 : z.2 * (q.scaleRoots a.1).derivative.eval a.2 = 0 := congrArg Prod.snd hz
    exact Prod.ext h1 ((mul_eq_zero.mp h3).resolve_right (vertical hc hm hd hu ht hy))
  have hinj : Function.Injective L.toLinearMap := hi
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinj)), hl⟩

private lemma ball_simply_connected {s : ℝ} (hs : 0 < s) : IsSimplyConnected (ball (0 : ℂ) s) := by
  have : ContractibleSpace (ball (0 : ℂ) s) :=
    (convex_ball (0 : ℂ) s).contractibleSpace ⟨0, mem_ball_self hs⟩
  exact (inferInstance : SimplyConnectedSpace (ball (0 : ℂ) s))

private lemma analytic_branch {q : ℂ[X]} {c : ℝ} (hc : 0 < c) (hm : q.Monic) (hd : 0 < q.natDegree)
    (hu : ∀ z, q.derivative.IsRoot z → ‖q.eval z‖ ≤ c) :
    let s := c ^ (-(1 / (q.natDegree : ℝ)))
    ∃ g : ℂ → ℂ, g 0 = 1 ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) s) ∧
      ∀ t ∈ ball (0 : ℂ) s, (q.scaleRoots t).eval (g t) = 1 := by
  classical
  set s := c ^ (-(1 / (q.natDegree : ℝ))) with hs_def
  have hs : 0 < s := Real.rpow_pos_of_pos hc _
  let D := ball (0 : ℂ) s
  let S := D ×ˢ ({1} : Set ℂ)
  have hcov : IsCoveringMapOn (family q) S := by
    refine (proper_family hm hd).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn ?_ ?_
    · rintro ⟨t, w⟩ _
      have hw : q.scaleRoots t - C w ≠ 0 :=
        ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_sub_C, natDegree_scaleRoots]; exact hd)
      refine ((finite_setOfPred_isRoot hw).image (fun y => (t, y))).subset ?_
      rintro ⟨u, y⟩ he
      change (u, (q.scaleRoots u).eval y) = (t, w) at he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨y, by simp [Polynomial.IsRoot], rfl⟩
    · intro a ha
      obtain ⟨e, he⟩ := regular_family hc hm hd hu a
        (by simpa [D] using (show a.1 ∈ ball (0 : ℂ) s from ha.1)) ha.2
      exact ⟨_, he.mem_toOpenPartialHomeomorph_source, by simp⟩
  let j : C(D, ℂ × ℂ) := ⟨fun t => (t.val, 1), continuous_subtype_val.prodMk continuous_const⟩
  have : SimplyConnectedSpace D := (ball_simply_connected hs).simplyConnectedSpace
  have : LocallyPathConnectedSpace D := isOpen_ball.locallyPathConnectedSpace
  let t₀ : D := ⟨0, mem_ball_self hs⟩
  have he : family q (0, 1) = j t₀ := by simp [family, hm.leadingCoeff, j, t₀]
  obtain ⟨G, ⟨hg0, hg⟩, _⟩ := hcov.existsUnique_continuousMap_lifts j he
    (fun t => ⟨t.property, rfl⟩)
  let g : ℂ → ℂ := fun t => if ht : t ∈ D then (G ⟨t, ht⟩).2 else 0
  have hval (t : D) : g t = (G t).2 := by simp only [g, dif_pos t.property]
  have hg1 (t : D) : (G t).1 = t.val := congrArg Prod.fst (congrFun hg t)
  have h0 : g 0 = 1 := (hval t₀).trans (congrArg Prod.snd hg0)
  have hroot (t : ℂ) (ht : t ∈ D) : (q.scaleRoots t).eval (g t) = 1 := by
    let z : D := ⟨t, ht⟩
    have hh : (q.scaleRoots (G z).1).eval (G z).2 = 1 := congrArg Prod.snd (congrFun hg z)
    rw [hg1, ← hval] at hh
    exact hh
  have hc_on : ContinuousOn g D := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (G.continuous.snd).congr (fun t => (hval t).symm)
  refine ⟨g, h0, DifferentiableOn.analyticOnNhd ?_ isOpen_ball, hroot⟩
  intro t ht
  let k := fun x : ℂ => (x, g x)
  obtain ⟨e, he⟩ := regular_family hc hm hd hu (k t)
    (by simpa [D, k] using ht) (hroot t ht)
  have hkc : ContinuousAt k t := continuousAt_id.prodMk
    (hc_on.continuousAt (isOpen_ball.mem_nhds ht))
  have hcomp : family q ∘ k =ᶠ[𝓝 t] fun x => (x, 1) := by
    filter_upwards [isOpen_ball.mem_nhds ht] with x hx
    exact Prod.ext rfl (hroot x hx)
  have hder := he.hasFDerivAt.of_comp_of_leftInverse hkc
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (1 : ℂ))).hasFDerivAt
    hcomp (f'symm := e.symm.toContinuousLinearMap) e.left_inv
  exact hder.differentiableAt.snd.differentiableWithinAt

private lemma nonvanishing {q : ℂ[X]} {s : ℝ} (hd : 0 < q.natDegree) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) s)) (h0 : g 0 = 1)
    (he : ∀ t ∈ ball (0 : ℂ) s, (q.scaleRoots t).eval (g t) = 1) :
    ∀ t ∈ ball (0 : ℂ) s, g t - t * deriv g t ≠ 0 := by
  intro t ht
  by_cases ht0 : t = 0
  · simp [ht0, h0]
  let w := fun x => g x / x
  have hinv (x : ℂ) (hx : x ∈ ball (0 : ℂ) s) (hx0 : x ≠ 0) :
      x ^ q.natDegree * q.eval (w x) = 1 := by
    rw [← scaleRoots_eval_mul, show x * w x = g x from mul_div_cancel₀ _ hx0, he x hx]
  have hq : q.eval (w t) ≠ 0 := right_ne_zero_of_mul_eq_one (hinv t ht ht0)
  intro hz
  have hw : HasDerivAt w 0 t := by
    have h := (hg t ht).differentiableAt.hasDerivAt.div (hasDerivAt_id' t) ht0
    rw [mul_one, mul_comm (deriv g t), ← sub_eq_zero.mp hz, sub_self, zero_div] at h
    exact h
  have hder := ((hasDerivAt_id' t).pow q.natDegree).mul ((q.hasDerivAt (w t)).comp t hw)
  have hc : (fun x => x ^ q.natDegree * (q.eval ∘ w) x) =ᶠ[𝓝 t] fun _ => (1 : ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds ht, eventually_ne_nhds ht0] with x hx hx0
    exact hinv x hx hx0
  have heq := hder.unique ((hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq hc)
  have hn : (q.natDegree : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp [Function.comp_apply, hn, ht0, hq] at heq

private lemma deriv_identity {q : ℂ[X]} {s : ℝ} (hd : 0 < q.natDegree) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) s))
    (he : ∀ t ∈ ball (0 : ℂ) s, (q.scaleRoots t).eval (g t) = 1)
    {u : ℂ} (hu : u ∈ ball (0 : ℂ) s) (hu0 : u ≠ 0) :
    u ^ (q.natDegree - 1) * q.derivative.eval (g u / u) * (g u - u * deriv g u) =
      (q.natDegree : ℂ) := by
  let w := fun x => g x / x
  have hinv (x : ℂ) (hx : x ∈ ball (0 : ℂ) s) (hx0 : x ≠ 0) :
      x ^ q.natDegree * q.eval (w x) = 1 := by
    rw [← scaleRoots_eval_mul, show x * w x = g x from mul_div_cancel₀ _ hx0, he x hx]
  have hw : HasDerivAt w ((deriv g u * u - g u) / u ^ 2) u := by
    simpa [mul_one] using (hg u hu).differentiableAt.hasDerivAt.div (hasDerivAt_id' u) hu0
  have hder := ((hasDerivAt_id' u).pow q.natDegree).mul ((q.hasDerivAt (w u)).comp u hw)
  have hc : (fun x => x ^ q.natDegree * (q.eval ∘ w) x) =ᶠ[𝓝 u] fun _ => (1 : ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds hu, eventually_ne_nhds hu0] with x hx hx0
    exact hinv x hx hx0
  have heq := hder.unique ((hasDerivAt_const u (1 : ℂ)).congr_of_eventuallyEq hc)
  have hval := hinv u hu hu0
  have hpu : u ^ q.natDegree = u ^ (q.natDegree - 1) * u := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
  simp only [Function.comp_apply, id_eq] at heq
  have hmul : (q.natDegree : ℂ) * u ^ (q.natDegree - 1) * q.eval (w u) * u +
      u ^ (q.natDegree - 1) * q.derivative.eval (w u) * (deriv g u * u - g u) = 0 := by
    have h1 := congrArg (fun z : ℂ => z * u) heq
    rw [hpu] at h1
    field_simp [hu0, hu2] at h1 ⊢
    linear_combination h1
  have h1 : u ^ (q.natDegree - 1) * q.eval (w u) * u = 1 := by
    rw [← hval, hpu]; ring
  linear_combination (q.natDegree : ℂ) * h1 - hmul

private lemma analytic_sqrt {s : ℝ} (hs : 0 < s) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) s)) (hf0 : f 0 = 1)
    (hne : ∀ z ∈ ball (0 : ℂ) s, f z ≠ 0) :
    ∃ H : ℂ → ℂ, H 0 = 1 ∧ AnalyticOnNhd ℂ H (ball (0 : ℂ) s) ∧
      ∀ z ∈ ball (0 : ℂ) s, H z ^ 2 = f z := by
  have hn : 0 ∉ f '' ball (0 : ℂ) s := by
    rintro ⟨z, hz, h⟩
    exact hne z hz h
  obtain ⟨h, hc, hh⟩ := Complex.exists_continuousOn_pow_eq (ball_simply_connected hs) isOpen_ball
    hf.continuousOn hn (n := 2) (by norm_num)
  have ha : AnalyticOnNhd ℂ h (ball (0 : ℂ) s) := by
    refine DifferentiableOn.analyticOnNhd ?_ isOpen_ball
    intro z hz
    have h0 : h z ≠ 0 := fun e => hne z hz (by rw [← hh, e]; norm_num)
    have hpow := (hasDerivAt_id' (h z)).pow 2
    have hcomp : (fun x : ℂ => x ^ 2) ∘ h =ᶠ[𝓝 z] f := Eventually.of_forall hh
    have hd := HasDerivAt.of_comp_left (hc.continuousAt (isOpen_ball.mem_nhds hz))
      hpow (hf z hz).differentiableAt.hasDerivAt (by simp [h0]) hcomp
    exact hd.differentiableAt.differentiableWithinAt
  refine ⟨fun t => h 0 * h t, ?_, analyticOnNhd_const.mul ha, ?_⟩
  · exact (pow_two (h 0)).symm.trans ((hh 0).trans hf0)
  · intro t _
    rw [mul_pow, hh, hh, hf0, one_mul]

private lemma deriv_H_zero {s : ℝ} (hs : 0 < s) {g H : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) s))
    (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) s))
    (hH0 : H 0 = 1)
    (hHsq : ∀ t ∈ ball (0 : ℂ) s, H t ^ 2 = g t - t * deriv g t) :
    deriv H 0 = 0 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) s := mem_ball_self hs
  have hl : HasDerivAt (fun t => H t ^ 2) (2 * H 0 * deriv H 0) 0 := by
    simpa [mul_comm, mul_assoc] using (hH 0 h0).differentiableAt.hasDerivAt.pow 2
  have hgd : HasDerivAt g (deriv g 0) 0 := (hg 0 h0).differentiableAt.hasDerivAt
  have hr : HasDerivAt (fun t => g t - t * deriv g t) 0 0 := by
    have ht : HasDerivAt (fun t => t * deriv g t) (1 * deriv g 0 + 0 * deriv (deriv g) 0) 0 :=
      (hasDerivAt_id' (0 : ℂ)).mul (hg.deriv 0 h0).differentiableAt.hasDerivAt
    simpa using hgd.sub ht
  have heq : (fun t => H t ^ 2) =ᶠ[𝓝 (0 : ℂ)] (fun t => g t - t * deriv g t) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) hHsq
  have h := hl.unique (hr.congr_of_eventuallyEq heq)
  rw [hH0, mul_one] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

private lemma poly_local_inj (p : ℂ[X]) {z₀ : ℂ} (hpd : p.derivative.eval z₀ ≠ 0) :
    ∃ U : Set ℂ, IsOpen U ∧ z₀ ∈ U ∧ Set.InjOn p.eval U := by
  let L : ℂ ≃L[ℂ] ℂ :=
    { toFun := fun x => p.derivative.eval z₀ * x
      invFun := fun x => (p.derivative.eval z₀)⁻¹ * x
      map_add' := fun x y => mul_add _ x y
      map_smul' := fun r x => by simp [mul_left_comm]
      left_inv := fun x => by simp [← mul_assoc, inv_mul_cancel₀ hpd]
      right_inv := fun x => by simp [← mul_assoc, mul_inv_cancel₀ hpd]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hstrict : HasStrictFDerivAt p.eval (L : ℂ →L[ℂ] ℂ) z₀ := by
    have hd : HasStrictDerivAt p.eval (p.derivative.eval z₀) z₀ :=
      (Polynomial.contDiff_aeval (R := ℂ) (S := ℂ) (n := 1) p).contDiffAt.hasStrictDerivAt
        (by norm_num) |>.congr_deriv (p.hasDerivAt z₀).deriv
    exact hd.hasStrictFDerivAt
  let φ := hstrict.toOpenPartialHomeomorph p.eval
  exact ⟨φ.source, φ.open_source, hstrict.mem_toOpenPartialHomeomorph_source, φ.injOn⟩

private lemma branch_root_sum {n : ℕ} {p : ℂ[X]} {c : ℝ} (hn : 2 ≤ n) (hc : 0 < c)
    (hm : p.Monic) (hd : p.natDegree = n)
    (hu : ∀ x : ℂ, p.derivative.IsRoot x → ‖p.eval x‖ ≤ c)
    {g H : ℂ → ℂ} (h0 : g 0 = 1)
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) (c ^ (-(1 / (n : ℝ))))))
    (he : ∀ t ∈ ball (0 : ℂ) (c ^ (-(1 / (n : ℝ)))), (p.scaleRoots t).eval (g t) = 1)
    (hHsq : ∀ t ∈ ball (0 : ℂ) (c ^ (-(1 / (n : ℝ)))), H t ^ 2 = g t - t * deriv g t)
    {ρ : ℝ} (hρ : c < ρ) (θ : ℝ) :
    ((p - C ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).roots.map
      (fun z => (‖p.derivative.eval z‖)⁻¹)).sum =
      (ρ ^ (1 / (n : ℝ) - 1) / (n : ℝ)) *
        ∑ ν : Fin n, ‖H (((ρ ^ (-(1 / (n : ℝ)))) : ℝ) *
          Complex.exp (-Complex.I * (((θ + 2 * Real.pi * (ν.val : ℝ)) / (n : ℝ)) : ℝ)))‖ ^ 2 := by
  have hnpos : 0 < n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hnpos
  set s := c ^ (-(1 / (n : ℝ))) with hs_def
  let tfn : Fin n → ℝ → ℂ := fun ν r => (r ^ (-(1 / (n : ℝ))) : ℝ) *
    Complex.exp (-Complex.I * (((θ + 2 * Real.pi * (ν.val : ℝ)) / (n : ℝ) : ℝ)))
  let zfn : Fin n → ℝ → ℂ := fun ν r => g (tfn ν r) / tfn ν r
  let w : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have ht_norm (ν : Fin n) {r : ℝ} (hr : 0 < r) : ‖tfn ν r‖ = r ^ (-(1 / (n : ℝ))) := by
    simp only [tfn, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos hr _).le,
      show (-Complex.I * (((θ + 2 * Real.pi * (ν.val : ℝ)) / (n : ℝ) : ℝ) : ℂ)) =
        ((-(θ + 2 * Real.pi * (ν.val : ℝ)) / (n : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have ht_mem (ν : Fin n) {r : ℝ} (hr : c < r) : tfn ν r ∈ ball (0 : ℂ) s := by
    rw [mem_ball_zero_iff, ht_norm ν (hc.trans hr)]
    exact Real.rpow_lt_rpow_of_exponent_neg hc hr (by positivity)
  have ht_ne (ν : Fin n) {r : ℝ} (hr : 0 < r) : tfn ν r ≠ 0 := by
    rw [← norm_pos_iff, ht_norm ν hr]
    exact Real.rpow_pos_of_pos hr _
  have ht_pow (ν : Fin n) {r : ℝ} (hr : 0 < r) :
      (tfn ν r) ^ n = ((r⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) := by
    simp only [tfn, mul_pow, ← Complex.exp_nat_mul]
    have h1 : (((r ^ (-(1 / (n : ℝ))) : ℝ) : ℂ)) ^ n = ((r⁻¹ : ℝ) : ℂ) := by
      exact_mod_cast radius_pow_eq hnpos hr
    have h2 : (n : ℂ) * (-Complex.I * (((θ + 2 * Real.pi * (ν.val : ℝ)) / (n : ℝ) : ℝ) : ℂ)) =
        -Complex.I * (θ : ℂ) + (-(ν.val : ℤ)) * (2 * Real.pi * Complex.I) := by
      have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
      push_cast
      field_simp [hnc]
      ring
    rw [h1, h2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hp_val (ν : Fin n) {r : ℝ} (hr : c < r) :
      p.eval (zfn ν r) = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
    have hrp := hc.trans hr
    have hmul : (tfn ν r) ^ n * p.eval (zfn ν r) = 1 := by
      rw [← hd, ← scaleRoots_eval_mul, show tfn ν r * zfn ν r = g (tfn ν r) from
        mul_div_cancel₀ _ (ht_ne ν hrp), he _ (ht_mem ν hr)]
    rw [ht_pow ν hrp] at hmul
    have hinv : (((r⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) *
        ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) = 1 := by
      have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hrp.ne'
      calc (((r⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) *
            ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
          = (((r⁻¹ : ℝ) : ℂ) * (r : ℂ)) *
              (Complex.exp (-Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ))) := by
              rw [Complex.exp_add]; ring
        _ = 1 := by push_cast; simp [inv_mul_cancel₀ hrc]
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hmul) (hmul.trans hinv.symm)
  have ht_cont (ν : Fin n) : ContinuousOn (tfn ν) (Ioi c) :=
    (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_id.rpow_const fun x hx => Or.inl (hc.trans hx).ne')).mul continuousOn_const
  have hz_cont (ν : Fin n) : ContinuousOn (zfn ν) (Ioi c) :=
    (hg.continuousOn.comp (ht_cont ν) (fun r hr => ht_mem ν hr)).div (ht_cont ν)
      (fun r hr => ht_ne ν (hc.trans hr))
  -- Distinctness of the n roots zfn ν ρ via connectedness of Ioi c + limit as r → ∞
  have hinj : Function.Injective (fun ν : Fin n => zfn ν ρ) := by
    intro μ ν hμν
    by_contra hne
    let S : Set (Ioi c) := {r | zfn μ r.val = zfn ν r.val}
    have hS_ne : S.Nonempty := ⟨⟨ρ, hρ⟩, hμν⟩
    have hS_cl : IsClosed S := isClosed_eq
      (continuousOn_iff_continuous_restrict.mp (hz_cont μ))
      (continuousOn_iff_continuous_restrict.mp (hz_cont ν))
    have hS_op : IsOpen S := by
      rw [isOpen_iff_mem_nhds]
      rintro ⟨r, hr⟩ heq
      have hrp : 0 < r := hc.trans hr
      have hpd : p.derivative.eval (zfn μ r) ≠ 0 := by
        intro hzero
        have hle := hu _ hzero
        rw [hp_val μ hr, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrp.le,
          show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, mul_one] at hle
        linarith
      obtain ⟨U, hUo, hUm, hUi⟩ := poly_local_inj p hpd
      have h1 : ∀ᶠ (q : Ioi c) in 𝓝 ⟨r, hr⟩, zfn μ q.val ∈ U :=
        (continuousOn_iff_continuous_restrict.mp (hz_cont μ)).continuousAt.preimage_mem_nhds
          (hUo.mem_nhds hUm)
      have h2 : ∀ᶠ (q : Ioi c) in 𝓝 ⟨r, hr⟩, zfn ν q.val ∈ U :=
        (continuousOn_iff_continuous_restrict.mp (hz_cont ν)).continuousAt.preimage_mem_nhds
          (hUo.mem_nhds (heq ▸ hUm))
      filter_upwards [h1, h2] with q hq1 hq2
      exact hUi hq1 hq2 ((hp_val μ q.property).trans (hp_val ν q.property).symm)
    have hS_univ : S = Set.univ := by
      haveI : ConnectedSpace (Ioi c) := isConnected_Ioi.to_subtype_iff_connectedSpace.mp isConnected_Ioi
      exact IsClopen.eq_univ ⟨hS_cl, hS_op⟩ hS_ne
    have hall : ∀ r : ℝ, c < r → zfn μ r = zfn ν r := fun r hr =>
      (Set.eq_univ_iff_forall.mp hS_univ) ⟨r, hr⟩
    -- Take r → ∞: g(tfn r) → 1, forcing exp(-I(θ+2πμ)/n) = exp(-I(θ+2πν)/n)
    have hlim_t (α : Fin n) : Tendsto (tfn α) atTop (𝓝 0) := by
      have hrp : Tendsto (fun r : ℝ => r ^ (-(1 / (n : ℝ)))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by positivity)
      have := (Complex.continuous_ofReal.tendsto 0 |>.comp hrp).mul tendsto_const_nhds
      simpa [tfn] using this
    have hlim_g (α : Fin n) : Tendsto (fun r => g (tfn α r)) atTop (𝓝 1) := by
      rw [← h0]
      exact (hg 0 (mem_ball_self hs)).continuousAt.tendsto.comp (hlim_t α)
    let eα : Fin n → ℂ := fun α =>
      Complex.exp (-Complex.I * (((θ + 2 * Real.pi * (α.val : ℝ)) / (n : ℝ) : ℝ)))
    have hconst_ev : (fun r => eα μ * g (tfn ν r)) =ᶠ[atTop] (fun r => eα ν * g (tfn μ r)) := by
      filter_upwards [eventually_gt_atTop c] with r hr
      have hrp : 0 < r := hc.trans hr
      have hrc : ((r ^ (-(1 / (n : ℝ))) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.rpow_pos_of_pos hrp _).ne'
      have hz := hall r hr
      dsimp only [zfn, tfn] at hz
      have hcross : g (tfn μ r) * tfn ν r = g (tfn ν r) * tfn μ r :=
        (div_eq_div_iff (ht_ne μ hrp) (ht_ne ν hrp)).mp hz
      dsimp only [tfn, eα] at hcross ⊢
      exact mul_left_cancel₀ hrc (by linear_combination -hcross)
    have heq_e : eα μ = eα ν := tendsto_nhds_unique
      (by simpa using (hlim_g ν).const_mul (eα μ))
      ((by simpa using (hlim_g μ).const_mul (eα ν)).congr' hconst_ev.symm)
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq_e
    have hsub : ((μ.val : ℝ) - (ν.val : ℝ)) = -(k : ℝ) * (n : ℝ) := by
      have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
      have h1 : (-Complex.I * (((θ + 2 * Real.pi * (μ.val : ℝ)) / (n : ℝ) : ℝ) : ℂ) -
          -Complex.I * (((θ + 2 * Real.pi * (ν.val : ℝ)) / (n : ℝ) : ℝ) : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := sub_eq_of_eq_add' hk
      have h2 : (((μ.val : ℝ) - (ν.val : ℝ) : ℝ) : ℂ) = ((-(k : ℝ) * (n : ℝ) : ℝ) : ℂ) := by
        push_cast at h1 ⊢
        field_simp [hnc] at h1
        have h3 : (2 * (Real.pi : ℂ) * Complex.I) * (((μ.val : ℂ) - (ν.val : ℂ)) + (k : ℂ) * (n : ℂ)) = 0 := by
          linear_combination -h1
        have h4 := (mul_eq_zero.mp h3).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hpi) hI)
        linear_combination h4
      exact_mod_cast h2
    have hsubZ : (μ.val : ℤ) - (ν.val : ℤ) = -k * (n : ℤ) := by exact_mod_cast hsub
    have hlt1 : (μ.val : ℤ) < n := by exact_mod_cast μ.isLt
    have hlt2 : (ν.val : ℤ) < n := by exact_mod_cast ν.isLt
    have hge1 : 0 ≤ (μ.val : ℤ) := by omega
    have hge2 : 0 ≤ (ν.val : ℤ) := by omega
    have hk0 : k = 0 := by nlinarith
    have hme : μ.val = ν.val := by omega
    exact hne (Fin.ext hme)
  -- Identify roots of p - C w with List.ofFn (fun ν => zfn ν ρ)
  have hdeg : (p - C w).natDegree = n := by rw [natDegree_sub_C, hd]
  have hne_pw : p - C w ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hroots_eq : (List.ofFn (fun ν : Fin n => zfn ν ρ) : Multiset ℂ) = (p - C w).roots := by
    have hnd : (List.ofFn (fun ν : Fin n => zfn ν ρ)).Nodup :=
      List.nodup_ofFn.mpr hinj
    have hsub : ∀ z ∈ (List.ofFn (fun ν : Fin n => zfn ν ρ) : Multiset ℂ), z ∈ (p - C w).roots := by
      intro z hz
      simp only [Multiset.mem_coe, List.mem_ofFn] at hz
      obtain ⟨ν, rfl⟩ := hz
      rw [mem_roots hne_pw, Polynomial.IsRoot, eval_sub, eval_C, hp_val ν hρ, sub_self]
    have hle : (List.ofFn (fun ν : Fin n => zfn ν ρ) : Multiset ℂ) ≤ (p - C w).roots :=
      (Multiset.le_iff_subset (by simpa using hnd)).mpr hsub
    have hcard : (p - C w).roots.card ≤ (List.ofFn (fun ν : Fin n => zfn ν ρ) : Multiset ℂ).card := by
      rw [Multiset.coe_card, List.length_ofFn, ← hdeg]
      exact card_roots' (p - C w)
    exact Multiset.eq_of_le_of_card_le hle hcard
  rw [← hroots_eq, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have hdi := deriv_identity (by omega : 0 < p.natDegree) hg he (ht_mem ν hρ) (ht_ne ν (hc.trans hρ))
  rw [hd, ← hHsq _ (ht_mem ν hρ)] at hdi
  have hnorm_eq := congrArg norm hdi
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast] at hnorm_eq
  have htn : ‖tfn ν ρ‖ ^ (n - 1) = ρ ^ (1 / (n : ℝ) - 1) := by
    rw [ht_norm ν (hc.trans hρ), ← Real.rpow_natCast, ← Real.rpow_mul (hc.trans hρ).le]
    congr 1
    have hnc : (n : ℝ) ≠ 0 := by exact_mod_cast hnpos.ne'
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub hnpos
    rw [hsub]
    field_simp [hnc]
    ring
  rw [htn] at hnorm_eq
  have hpd_pos : 0 < ‖p.derivative.eval (zfn ν ρ)‖ := by
    by_contra hnp
    have hz : ‖p.derivative.eval (zfn ν ρ)‖ = 0 := le_antisymm (le_of_not_gt hnp) (norm_nonneg _)
    rw [hz, mul_zero, zero_mul] at hnorm_eq
    linarith
  have hρ_pos : 0 < ρ ^ (1 / (n : ℝ) - 1) := Real.rpow_pos_of_pos (hc.trans hρ) _
  change (‖p.derivative.eval (zfn ν ρ)‖)⁻¹ =
    (ρ ^ (1 / (n : ℝ) - 1) / (n : ℝ)) * ‖H (tfn ν ρ)‖ ^ 2
  have h_eq : ‖p.derivative.eval (zfn ν ρ)‖ *
      ((ρ ^ (1 / (n : ℝ) - 1) / (n : ℝ)) * ‖H (tfn ν ρ)‖ ^ 2) = 1 := by
    have hn_ne : (n : ℝ) ≠ 0 := hnr.ne'
    field_simp [hn_ne]
    linarith
  exact eq_of_mul_eq_mul_left hpd_pos.ne' (by rw [mul_inv_cancel₀ hpd_pos.ne', h_eq])

end ScaledInverseC

open ScaledInverseC

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hn p c hc hm hd hu
  have hnpos : 0 < p.natDegree := by omega
  have hs : 0 < c ^ (-(1 / (n : ℝ))) := Real.rpow_pos_of_pos hc _
  obtain ⟨g, h0, hg, he⟩ := analytic_branch hc hm hnpos hu
  rw [hd] at hg he
  have ha : AnalyticOnNhd ℂ (fun t => g t - t * deriv g t) (ball (0 : ℂ) (c ^ (-(1 / (n : ℝ))))) :=
    hg.sub (analyticOnNhd_id.mul hg.deriv)
  have hne : ∀ t ∈ ball (0 : ℂ) (c ^ (-(1 / (n : ℝ)))), g t - t * deriv g t ≠ 0 := by
    simpa [hd] using nonvanishing hnpos (by rwa [hd]) h0 (by rwa [hd])
  obtain ⟨H, hH0, hH, hHsq⟩ := analytic_sqrt hs ha (by simp [h0]) hne
  have hHd : deriv H 0 = 0 := deriv_H_zero hs hg hH hH0 hHsq
  refine ⟨g, H, h0, hg, he, hH0, hHd, hH, hHsq, ?_⟩
  intro ρ hρ θ
  exact branch_root_sum hn hc hm hd hu h0 hg he hHsq hρ θ

end
