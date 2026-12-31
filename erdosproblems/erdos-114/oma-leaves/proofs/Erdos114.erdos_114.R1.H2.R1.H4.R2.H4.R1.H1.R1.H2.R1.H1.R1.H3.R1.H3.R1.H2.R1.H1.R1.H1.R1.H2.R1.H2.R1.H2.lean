import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
Taylor expansion of `H β t` in `t` at `0` for `β ∈ ball (0 : ℂ) (2/5)`.
Define `h k β := (2 * π * I)⁻¹ * ∮ t in C(0, r₁), (t ^ (k + 1))⁻¹ * H β t`
with `r₁ := (3/5)^(1/n) / 2 < r₀ := (3/5)^(1/n) < s β`.
1. Nonvanishing of `((F β).scaleRoots t).derivative.eval (g β t)` and `g β t - t * deriv (g β) t`
   on `ball 0 (s β)`.
2. Joint `DifferentiableOn ℂ` of `g` and `H` on `ball 0 (2/5) ×ˢ ball 0 r₀` via the inverse
   function theorem restricted to `Ω_reg := {p ∈ Ω | ∂_y Φ p ≠ 0}` (no circularity!) +
   radial clopen uniqueness from `t = 0`.
3. Holomorphy of `β ↦ h (j+2) β` on `ball 0 (2/5)` by differentiating the circle integral
   under the integral sign (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`).
4. Power series identity and absolute summability on `ball 0 (s β)` via Cauchy power series
   and `HasFPowerSeriesOnBall` uniqueness (`h 0 β = 1`, `h 1 β = 0`).
-/

open Polynomial Complex MeasureTheory Set Metric Filter Topology Finset
open scoped ContDiff Real

noncomputable section

namespace ScaledInverseSeries

private lemma radius_eq {n : ℕ} {β : ℂ} (hβ : ‖β‖ < 1) :
    (1 / (1 - ‖β‖)) ^ (-(1 / (n : ℝ))) = (1 - ‖β‖) ^ (1 / (n : ℝ)) := by
  have hpos : 0 < 1 - ‖β‖ := by linarith
  rw [one_div, Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le, neg_neg]

private lemma rpow_neg_div_pow {ρ : ℝ} (hρ : 0 < ρ) (n k : ℕ) :
    (ρ ^ (-(1 / (n : ℝ)))) ^ k = ρ ^ (-(k : ℝ) / (n : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
  congr 1
  ring

private lemma nonvanishing_of_eq {p : ℂ[X]} {s : ℝ} (hd : 0 < p.natDegree) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (ball 0 s)) (h0 : g 0 = 1)
    (he : ∀ t ∈ ball 0 s, (p.scaleRoots t).eval (g t) = 1) :
    ∀ t ∈ ball 0 s, g t - t * deriv g t ≠ 0 := by
  intro t ht
  by_cases ht0 : t = 0
  · simp [ht0, h0]
  let w := fun x => g x / x
  have hinv (x : ℂ) (hx : x ∈ ball 0 s) (hx0 : x ≠ 0) :
      x ^ p.natDegree * p.eval (w x) = 1 := by
    rw [← scaleRoots_eval_mul, show x * w x = g x from mul_div_cancel₀ _ hx0, he x hx]
  have hp : p.eval (w t) ≠ 0 := right_ne_zero_of_mul_eq_one (hinv t ht ht0)
  intro hz
  have hw : HasDerivAt w 0 t := by
    have h := (hg t ht).differentiableAt.hasDerivAt.div (hasDerivAt_id' t) ht0
    rw [mul_one, mul_comm (deriv g t), ← sub_eq_zero.mp hz, sub_self, zero_div] at h
    exact h
  have hder := ((hasDerivAt_id' t).pow p.natDegree).mul ((p.hasDerivAt (w t)).comp t hw)
  have hc : (fun x => x ^ p.natDegree * (p.eval ∘ w) x) =ᶠ[𝓝 t] fun _ => (1 : ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds ht, eventually_ne_nhds ht0] with x hx hx0
    exact hinv x hx hx0
  have heq := hder.unique ((hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq hc)
  have hn : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp [Function.comp_apply, hn, ht0, hp] at heq

private lemma vertical_from_root {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]} (hm : p.Monic) (hd : p.natDegree = n)
    {s : ℝ} (hs : 0 < s) {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (ball 0 s))
    (he : ∀ t ∈ ball 0 s, (p.scaleRoots t).eval (g t) = 1)
    {t : ℂ} (ht : t ∈ ball 0 s) :
    (p.scaleRoots t).derivative.eval (g t) ≠ 0 := by
  by_cases ht0 : t = 0
  · subst ht0
    have h1 := he 0 (mem_ball_self hs)
    rw [scaleRoots_zero, hm.leadingCoeff, one_smul, hd] at h1 ⊢
    have hgn : g 0 ≠ 0 := by intro hz; simp [hz, zero_pow (by omega : n ≠ 0)] at h1
    simp [derivative_X_pow, show n ≠ 0 by omega, hgn]
  · let w := fun x => g x / x
    have hinv (x : ℂ) (hx : x ∈ ball 0 s) (hx0 : x ≠ 0) :
        x ^ n * p.eval (w x) = 1 := by
      rw [← hd, ← scaleRoots_eval_mul, show x * w x = g x from mul_div_cancel₀ _ hx0, he x hx]
    have hw : HasDerivAt w ((deriv g t * t - g t) / t ^ 2) t := by
      simpa [mul_one] using (hg t ht).differentiableAt.hasDerivAt.div (hasDerivAt_id' t) ht0
    have hder := ((hasDerivAt_id' t).pow n).mul ((p.hasDerivAt (w t)).comp t hw)
    have hc : (fun x => x ^ n * (p.eval ∘ w) x) =ᶠ[𝓝 t] fun _ => (1 : ℂ) := by
      filter_upwards [isOpen_ball.mem_nhds ht, eventually_ne_nhds ht0] with x hx hx0
      exact hinv x hx hx0
    have heq := hder.unique ((hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq hc)
    have hsc_der : t * (p.scaleRoots t).derivative.eval (g t) = t ^ n * p.derivative.eval (w t) := by
      have hd1 := ((p.scaleRoots t).hasDerivAt (t * w t)).comp (w t) ((hasDerivAt_id' (w t)).const_mul t)
      have hd2 := (p.hasDerivAt (w t)).const_mul (t ^ p.natDegree)
      have he' : (fun z => (p.scaleRoots t).eval (t * z)) = fun z => t ^ p.natDegree * p.eval z :=
        funext (fun z => scaleRoots_eval_mul p z t)
      have h := hd1.unique (he'.symm ▸ hd2)
      rw [mul_div_cancel₀ _ ht0, hd] at h
      linear_combination h
    intro hzero
    rw [hzero, mul_zero] at hsc_der
    have hpd0 : p.derivative.eval (w t) = 0 :=
      (mul_eq_zero.mp hsc_der.symm).resolve_left (pow_ne_zero n ht0)
    simp only [Function.comp_apply, id_eq, hpd0, mul_zero, add_zero] at heq
    have hpu : t ^ n = t ^ (n - 1) * t := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ]
    have hmul : (n : ℂ) * (t ^ (n - 1) * t * p.eval (w t)) = 0 := by
      have h1 := congrArg (fun z : ℂ => z * t) heq
      linear_combination h1
    rw [← hpu, hinv t ht ht0, mul_one] at hmul
    exact (by exact_mod_cast (show n ≠ 0 by omega) : (n : ℂ) ≠ 0) hmul

private lemma local_sqrt_branch {w₀ z₀ : ℂ} (hsq : z₀ ^ 2 = w₀) (hne : w₀ ≠ 0) :
    ∃ (V : Set ℂ) (ψ : ℂ → ℂ),
      IsOpen V ∧ w₀ ∈ V ∧ 0 ∉ V ∧ DifferentiableOn ℂ ψ V ∧ ψ w₀ = z₀ ∧
      ∀ w ∈ V, ψ w ^ 2 = w := by
  have hz0 : z₀ ≠ 0 := by intro hz; simp [hz] at hsq; exact hne hsq.symm
  let L : ℂ ≃L[ℂ] ℂ :=
    { toFun := fun x => (2 * z₀) * x
      invFun := fun x => (2 * z₀)⁻¹ * x
      map_add' := fun x y => mul_add _ x y
      map_smul' := fun r x => by simp [mul_left_comm]
      left_inv := fun x => by simp [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hz0)]
      right_inv := fun x => by simp [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero two_ne_zero hz0)]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hstrict : HasStrictFDerivAt (fun z : ℂ => z ^ 2) (L : ℂ →L[ℂ] ℂ) z₀ := by
    have hd : HasStrictDerivAt (fun z : ℂ => z ^ 2) (2 * z₀) z₀ := by
      simpa [mul_comm] using (hasStrictDerivAt_id z₀).pow 2
    exact hd.hasStrictFDerivAt
  let φ := hstrict.toOpenPartialHomeomorph (fun z : ℂ => z ^ 2)
  have hz_src : z₀ ∈ φ.source := hstrict.mem_toOpenPartialHomeomorph_source
  let V := (φ.target \ {0}) ∩ (φ.symm ⁻¹' {z : ℂ | z ≠ 0})
  have hV_op : IsOpen V :=
    (φ.open_target.sdiff isClosed_singleton).inter
      (φ.continuousOn_symm.isOpen_inter_preimage φ.open_target isOpen_ne)
  have hw₀_tgt : w₀ ∈ φ.target := hsq ▸ φ.map_source hz_src
  have hsymm0 : φ.symm w₀ = z₀ := hsq ▸ φ.left_inv hz_src
  have hw₀_V : w₀ ∈ V := ⟨⟨hw₀_tgt, hne⟩, by simp [hsymm0, hz0]⟩
  have hψ_diff : DifferentiableOn ℂ φ.symm V := by
    intro w hw
    have hq_src : φ.symm w ∈ φ.source := φ.map_target hw.1.1
    have hq_ne : φ.symm w ≠ 0 := hw.2
    have hq_sq : (φ.symm w) ^ 2 = w := φ.right_inv hw.1.1
    let Lq : ℂ ≃L[ℂ] ℂ :=
      { toFun := fun x => (2 * φ.symm w) * x
        invFun := fun x => (2 * φ.symm w)⁻¹ * x
        map_add' := fun x y => mul_add _ x y
        map_smul' := fun r x => by simp [mul_left_comm]
        left_inv := fun x => by simp [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hq_ne)]
        right_inv := fun x => by simp [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero two_ne_zero hq_ne)]
        continuous_toFun := continuous_const.mul continuous_id
        continuous_invFun := continuous_const.mul continuous_id }
    have hsq_d : HasStrictFDerivAt (fun z : ℂ => z ^ 2) (Lq : ℂ →L[ℂ] ℂ) (φ.symm w) := by
      have hd : HasStrictDerivAt (fun z : ℂ => z ^ 2) (2 * φ.symm w) (φ.symm w) := by
        simpa [mul_comm] using (hasStrictDerivAt_id (φ.symm w)).pow 2
      exact hd.hasStrictFDerivAt
    have hloc := hsq_d.to_localInverse Lq
    have hcongr : φ.symm =ᶠ[𝓝 w] hsq_d.localInverse (fun z : ℂ => z ^ 2) Lq (φ.symm w) := by
      have h1 : ∀ᶠ u in 𝓝 w, hsq_d.localInverse (fun z : ℂ => z ^ 2) Lq (φ.symm w) ((φ.symm u) ^ 2) = φ.symm u := by
        have hcont : ContinuousAt φ.symm w := φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds hw.1.1)
        exact hcont.eventually hsq_d.eventually_left_inverse
      filter_upwards [h1, φ.open_target.mem_nhds hw.1.1] with u hu htu
      rw [φ.right_inv htu] at hu
      exact hu.symm
    have h_at := (hq_sq ▸ hloc).congr_of_eventuallyEq hcongr
    exact h_at.hasFDerivAt.differentiableAt.differentiableWithinAt
  exact ⟨V, φ.symm, hV_op, hw₀_V, fun h => h.1.2 rfl, hψ_diff, hsymm0, fun w hw => φ.right_inv hw.1.1⟩

private lemma diff_g_and_H {n : ℕ} (hn : 2 ≤ n)
    {F : ℂ → ℂ[X]} {g H : ℂ → ℂ → ℂ}
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n)
    (hFdiff : ∀ j : ℕ, DifferentiableOn ℂ (fun β => (F β).coeff j) (ball (0 : ℂ) 1))
    (hgh : ∀ β ∈ ball (0 : ℂ) 1,
      let s := (1 / (1 - ‖β‖)) ^ (-(1 / (n : ℝ)))
      g β 0 = 1 ∧ AnalyticOnNhd ℂ (g β) (ball 0 s) ∧
      (∀ t ∈ ball 0 s, ((F β).scaleRoots t).eval (g β t) = 1) ∧
      H β 0 = 1 ∧ deriv (H β) 0 = 0 ∧ AnalyticOnNhd ℂ (H β) (ball 0 s) ∧
      (∀ t ∈ ball 0 s, H β t ^ 2 = g β t - t * deriv (g β) t)) :
    let r₀ : ℝ := (3 / 5 : ℝ) ^ (1 / (n : ℝ))
    DifferentiableOn ℂ (fun p : ℂ × ℂ => g p.1 p.2) (ball (0 : ℂ) (2 / 5) ×ˢ ball (0 : ℂ) r₀) ∧
    DifferentiableOn ℂ (fun p : ℂ × ℂ => H p.1 p.2) (ball (0 : ℂ) (2 / 5) ×ˢ ball (0 : ℂ) r₀) := by
  set r₀ : ℝ := (3 / 5 : ℝ) ^ (1 / (n : ℝ))
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos (by norm_num) _
  have hsub_s {β : ℂ} (hβ : β ∈ ball (0 : ℂ) (2 / 5)) :
      r₀ < (1 / (1 - ‖β‖)) ^ (-(1 / (n : ℝ))) := by
    have hβ1 : ‖β‖ < 2 / 5 := by simpa [mem_ball_zero_iff] using hβ
    rw [radius_eq (by linarith)]
    exact Real.rpow_lt_rpow (by norm_num) (by linarith) (by positivity)
  have hβ_in1 {β : ℂ} (hβ : β ∈ ball (0 : ℂ) (2 / 5)) : β ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff] at hβ ⊢; linarith
  let Φ : (ℂ × ℂ) × ℂ → ℂ := fun p =>
    (∑ i ∈ range (n + 1), (F p.1.1).coeff i * p.1.2 ^ (n - i) * p.2 ^ i) - 1
  let dΦ : (ℂ × ℂ) × ℂ → ℂ := fun p =>
    ∑ i ∈ range (n + 1), (i : ℂ) * (F p.1.1).coeff i * p.1.2 ^ (n - i) * p.2 ^ (i - 1)
  have hΦ_eq {β t y : ℂ} (hβ : β ∈ ball (0 : ℂ) 1) :
      Φ ((β, t), y) = ((F β).scaleRoots t).eval y - 1 := by
    simp only [Φ, sub_left_inj]
    have hd := (hF β hβ).2
    rw [← eval_eq_sum_range' (show ((F β).scaleRoots t).natDegree < n + 1 by
      rw [natDegree_scaleRoots, hd]; omega)]
    exact Finset.sum_congr rfl fun i _ => by rw [coeff_scaleRoots, hd]
  have hdΦ_eq {β t y : ℂ} (hβ : β ∈ ball (0 : ℂ) 1) :
      dΦ ((β, t), y) = ((F β).scaleRoots t).derivative.eval y := by
    have hd := (hF β hβ).2
    have he : ((F β).scaleRoots t) =
        ∑ i ∈ range (n + 1), C ((F β).coeff i * t ^ (n - i)) * X ^ i := by
      ext k
      rw [coeff_scaleRoots, hd]
      simp only [finset_sum_coeff, coeff_C_mul, coeff_X_pow]
      by_cases hk : k < n + 1
      · rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro h; exact absurd (mem_range.mpr hk) h
      · simp only [Finset.sum_eq_zero fun b hb => by
          have : k ≠ b := by have := mem_range.mp hb; omega
          simp [this]]
        have : (F β).coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        simp [this]
    rw [he, map_sum, eval_finset_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [derivative_C_mul, derivative_X_pow, mul_assoc, mul_left_comm, mul_comm]
  let Ω : Set ((ℂ × ℂ) × ℂ) := (ball (0 : ℂ) (2 / 5) ×ˢ ball (0 : ℂ) r₀) ×ˢ Set.univ
  have hΩ_op : IsOpen Ω := (isOpen_ball.prod isOpen_ball).prod isOpen_univ
  have hΦ_diff : DifferentiableOn ℂ Φ Ω := by
    refine DifferentiableOn.sub ?_ (differentiableOn_const 1)
    refine DifferentiableOn.sum fun i _ => ?_
    have hc : DifferentiableOn ℂ (fun p : (ℂ × ℂ) × ℂ => (F p.1.1).coeff i) Ω :=
      (hFdiff i).comp (differentiable_fst.comp differentiable_fst).differentiableOn
        (fun p hp => hβ_in1 hp.1.1)
    exact (hc.mul (((differentiable_snd.comp differentiable_fst).pow (n - i)).differentiableOn)).mul
      ((differentiable_snd.pow i).differentiableOn)
  have hdΦ_cont : ContinuousOn dΦ Ω := by
    refine continuousOn_finset_sum _ fun i _ => ?_
    have hc : ContinuousOn (fun p : (ℂ × ℂ) × ℂ => (F p.1.1).coeff i) Ω :=
      (hFdiff i).continuousOn.comp (continuous_fst.comp continuous_fst).continuousOn
        (fun p hp => hβ_in1 hp.1.1)
    exact ((continuousOn_const.mul hc).mul
      ((continuous_snd.comp continuous_fst).pow (n - i)).continuousOn).mul
      ((continuous_snd.pow (i - 1)).continuousOn)
  let Ω_reg : Set ((ℂ × ℂ) × ℂ) := {p ∈ Ω | dΦ p ≠ 0}
  have hΩ_reg_op : IsOpen Ω_reg := hdΦ_cont.isOpen_inter_preimage hΩ_op isOpen_ne
  let Ψ : (ℂ × ℂ) × ℂ → (ℂ × ℂ) × ℂ := fun p => (p.1, Φ p)
  have hΨ_ana : AnalyticOnNhd ℂ Ψ Ω :=
    (differentiable_fst.differentiableOn.prodMk hΦ_diff).analyticOnNhd hΩ_op
  have hΨ_bij {q : (ℂ × ℂ) × ℂ} (hq : q ∈ Ω_reg) :
      ∃ e : ((ℂ × ℂ) × ℂ) ≃L[ℂ] ((ℂ × ℂ) × ℂ),
        HasStrictFDerivAt Ψ (e : ((ℂ × ℂ) × ℂ) →L[ℂ] ((ℂ × ℂ) × ℂ)) q := by
    have hL : HasStrictFDerivAt Ψ (fderiv ℂ Ψ q) q :=
      (hΨ_ana q hq.1).contDiffAt.hasStrictFDerivAt (by norm_num)
    let L := fderiv ℂ Ψ q
    have hL_fst : (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ℂ).comp L =
        ContinuousLinearMap.fst ℂ (ℂ × ℂ) ℂ :=
      ((hasFDerivAt_fst (𝕜 := ℂ) (p := Ψ q)).comp q hL.hasFDerivAt).unique
        (hasFDerivAt_fst (p := q))
    have hL_v : L ((0, 0), 1) = ((0, 0), dΦ q) := by
      have hline : HasDerivAt (fun y : ℂ => (q.1, y)) ((0, 0), 1) q.2 :=
        (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2)
      have h1 := HasFDerivAt.comp_hasDerivAt q.2 hL.hasFDerivAt hline
      have h2 : HasDerivAt (fun y : ℂ => (q.1, Φ (q.1, y))) ((0, 0), dΦ q) q.2 := by
        refine (hasDerivAt_const q.2 q.1).prodMk ?_
        have hβ1 := hβ_in1 hq.1.1.1
        have hfeq : (fun y : ℂ => Φ (q.1, y)) =
            fun y : ℂ => ((F q.1.1).scaleRoots q.1.2).eval y - 1 := funext fun y => hΦ_eq hβ1
        rw [hfeq, hdΦ_eq hβ1]
        simpa using ((F q.1.1).scaleRoots q.1.2).hasDerivAt q.2 |>.sub_const 1
      exact h1.unique h2
    have hL_inj : Function.Injective L := by
      apply (injective_iff_map_eq_zero L).mpr
      intro z hz
      have h1 : z.1 = (0, 0) := calc
        z.1 = (L z).1 := (congrArg (fun M => M z) hL_fst).symm
        _ = (0, 0) := by rw [hz]; rfl
      have h2 : z = z.2 • (((0, 0), 1) : (ℂ × ℂ) × ℂ) := by ext <;> simp [h1]
      rw [h2, map_smul, hL_v] at hz
      have h3 : z.2 * dΦ q = 0 := congrArg Prod.snd hz
      exact Prod.ext h1 ((mul_eq_zero.mp h3).resolve_right hq.2)
    exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hL_inj)
      (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hL_inj)), hL⟩
  have hchart {β t : ℂ} (hβ : β ∈ ball (0 : ℂ) (2 / 5)) (ht : t ∈ ball (0 : ℂ) r₀) :
      ∃ (U : Set (ℂ × ℂ)) (ε : ℝ) (φ : ℂ × ℂ → ℂ),
        IsOpen U ∧ (β, t) ∈ U ∧ 0 < ε ∧ DifferentiableOn ℂ φ U ∧ φ (β, t) = g β t ∧
        ∀ p ∈ U, Φ (p, φ p) = 0 ∧
          ∀ y : ℂ, ‖y - g β t‖ < ε → Φ (p, y) = 0 → y = φ p := by
    have hβ1 := hβ_in1 hβ
    have hs_lt := hsub_s hβ
    have hs_pos : 0 < (1 / (1 - ‖β‖)) ^ (-(1 / (n : ℝ))) := hr₀_pos.trans hs_lt
    have ⟨_, hga, hgr, _, _, _, _⟩ := hgh β hβ1
    let a : (ℂ × ℂ) × ℂ := ((β, t), g β t)
    have ha_reg : a ∈ Ω_reg := ⟨⟨⟨hβ, ht⟩, trivial⟩, by
      rw [hdΦ_eq hβ1]
      exact vertical_from_root hn (hF β hβ1).1 (hF β hβ1).2 hs_pos hga hgr
        (ball_subset_ball hs_lt.le ht)⟩
    obtain ⟨e, hLe⟩ := hΨ_bij ha_reg
    let invH := hLe.toOpenPartialHomeomorph Ψ
    have ha_src : a ∈ invH.source := hLe.mem_toOpenPartialHomeomorph_source
    have hΨa : Ψ a = ((β, t), 0) := Prod.ext rfl (by
      rw [hΦ_eq hβ1, hgr t (ball_subset_ball hs_lt.le ht), sub_self])
    obtain ⟨V₁, ε, hV₁_op, hV₁_mem, hε_pos, hprod_sub⟩ := by
      obtain ⟨u, v, hu, hv, ha, hb, hsub⟩ :=
        isOpen_prod_iff.mp (invH.open_source.inter hΩ_reg_op) (β, t) (g β t) ⟨ha_src, ha_reg⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hv (g β t) hb
      exact ⟨u, ε, hu, ha, hε, (Set.prod_mono Subset.rfl hball).trans hsub⟩
    let U : Set (ℂ × ℂ) := V₁ ∩ ((fun p : ℂ × ℂ => (p, (0 : ℂ))) ⁻¹'
      (invH.target ∩ (invH.symm ⁻¹' (V₁ ×ˢ ball (g β t) ε))))
    have hU_op : IsOpen U := hV₁_op.inter
      ((invH.open_target.inter (invH.continuousOn_symm.isOpen_inter_preimage invH.open_target
        (hV₁_op.prod isOpen_ball))).preimage (continuous_id.prodMk continuous_const))
    have hU_mem : (β, t) ∈ U := ⟨hV₁_mem, hΨa ▸ invH.map_source ha_src, by
      rw [Set.mem_preimage, ← hΨa, invH.left_inv ha_src]
      exact ⟨hV₁_mem, mem_ball_self hε_pos⟩⟩
    let φ : ℂ × ℂ → ℂ := fun p => (invH.symm (p, 0)).2
    have hφ_diff : DifferentiableOn ℂ φ U := by
      intro p hp
      have hm_tgt : (p, (0 : ℂ)) ∈ invH.target := hp.2.1
      have hm_reg : invH.symm (p, 0) ∈ Ω_reg := (hprod_sub hp.2.2).2
      have hm_eq : Ψ (invH.symm (p, 0)) = (p, 0) := invH.right_inv hm_tgt
      obtain ⟨ep, hψ_p⟩ := hΨ_bij hm_reg
      have hloc := hψ_p.to_localInverse ep
      have hcongr : invH.symm =ᶠ[𝓝 (p, (0 : ℂ))] hψ_p.localInverse Ψ ep (invH.symm (p, 0)) := by
        have hcont := invH.continuousOn_symm.continuousAt (invH.open_target.mem_nhds hm_tgt)
        filter_upwards [hcont.eventually hψ_p.eventually_left_inverse,
          invH.open_target.mem_nhds hm_tgt] with u hu htu
        rw [invH.right_inv htu] at hu
        exact hu.symm
      have h_symm_d := (hm_eq ▸ hloc).congr_of_eventuallyEq hcongr
      exact (h_symm_d.hasFDerivAt.comp p
        (hasFDerivAt_id p |>.prodMk (hasFDerivAt_const p (0 : ℂ)))).differentiableAt.snd.differentiableWithinAt
    refine ⟨U, ε, φ, hU_op, hU_mem, hε_pos, hφ_diff, ?_, fun p hp => ?_⟩
    · change (invH.symm ((β, t), 0)).2 = g β t
      rw [← hΨa, invH.left_inv ha_src]
    · have hm_eq : Ψ (invH.symm (p, 0)) = (p, 0) := invH.right_inv hp.2.1
      have hfp : (invH.symm (p, 0)).1 = p := congrArg Prod.fst hm_eq
      have hzp : Φ (p, φ p) = 0 := by
        have hz := congrArg Prod.snd hm_eq
        rwa [show invH.symm (p, 0) = (p, φ p) from Prod.ext hfp rfl] at hz
      refine ⟨hzp, fun y hy hy0 => ?_⟩
      have hmem_y : (p, y) ∈ invH.source := (hprod_sub ⟨hp.1, hy⟩).1
      have hmem_φ : (p, φ p) ∈ invH.source := by
        have := invH.map_target hp.2.1
        rwa [show invH.symm (p, 0) = (p, φ p) from Prod.ext hfp rfl] at this
      exact congrArg Prod.snd (invH.injOn hmem_y hmem_φ (Prod.ext rfl (hy0.trans hzp.symm)))
  -- Prove DifferentiableAt of g at every (β₀, t₀) ∈ ball (2/5) ×ˢ ball r₀ via radial clopenness
  have hg_diff : DifferentiableOn ℂ (fun p : ℂ × ℂ => g p.1 p.2)
      (ball (0 : ℂ) (2 / 5) ×ˢ ball (0 : ℂ) r₀) := by
    intro ⟨β₀, t₀⟩ ⟨hβ₀, ht₀⟩
    have hβ₀1 := hβ_in1 hβ₀
    -- Helper: if g agrees with φ on a neighborhood of (β₀, t_a), it is locally diff at (β₀, t_a).
    let Good : ℝ → Prop := fun u =>
      ∃ (W : Set (ℂ × ℂ)), IsOpen W ∧ (β₀, (u : ℂ) * t₀) ∈ W ∧
        DifferentiableOn ℂ (fun p : ℂ × ℂ => g p.1 p.2) W
    have ht_in (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : (u : ℂ) * t₀ ∈ ball (0 : ℂ) r₀ := by
      rw [mem_ball_zero_iff] at ht₀ ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans_lt ht₀
    have hGood_of_match {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
        {V : Set ℂ} {δ : ℝ} (hV_op : IsOpen V) (hβV : β₀ ∈ V) (hδ : 0 < δ)
        (hV_sub : V ⊆ ball (0 : ℂ) (2 / 5))
        (ht_sub : ball ((u : ℂ) * t₀) δ ⊆ ball (0 : ℂ) r₀)
        {U : Set (ℂ × ℂ)} {ε : ℝ} {φ : ℂ × ℂ → ℂ}
        (hVU : V ×ˢ ball ((u : ℂ) * t₀) δ ⊆ U)
        (hφ_diff : DifferentiableOn ℂ φ U)
        (huniq : ∀ p ∈ U, Φ (p, φ p) = 0 ∧ ∀ y, ‖y - g β₀ ((u : ℂ) * t₀)‖ < ε → Φ (p, y) = 0 → y = φ p)
        (hε : 0 < ε)
        (hφ_close : ∀ p ∈ V ×ˢ ball ((u : ℂ) * t₀) δ, ‖φ p - g β₀ ((u : ℂ) * t₀)‖ < ε / 2)
        {t_seed : ℂ} (hseed_mem : t_seed ∈ ball ((u : ℂ) * t₀) δ)
        (hseed_eq : ∀ β ∈ V, g β t_seed = φ (β, t_seed)) :
        ∀ p ∈ V ×ˢ ball ((u : ℂ) * t₀) δ, g p.1 p.2 = φ p := by
      rintro ⟨β, t⟩ ⟨hβV', htB⟩
      have hβ1 := hβ_in1 (hV_sub hβV')
      have hs_lt := hsub_s (hV_sub hβV')
      let S : Set (ball ((u : ℂ) * t₀) δ) := {z | g β z.val = φ (β, z.val)}
      have hSne : S.Nonempty := ⟨⟨t_seed, hseed_mem⟩, hseed_eq β hβV'⟩
      have hcg : Continuous (fun z : ball ((u : ℂ) * t₀) δ => g β z.val) :=
        ((hgh β hβ1).2.1.continuousOn.mono
          (fun x hx => ball_subset_ball hs_lt.le (ht_sub hx))).comp_continuous
          continuous_subtype_val (fun z => z.property)
      have hcφ : Continuous (fun z : ball ((u : ℂ) * t₀) δ => φ (β, z.val)) :=
        (hφ_diff.continuousOn.mono hVU).comp_continuous
          (continuous_const.prodMk continuous_subtype_val) (fun z => ⟨hβV', z.property⟩)
      have hScl : IsClosed S := isClosed_eq hcg hcφ
      have hSop : IsOpen S := by
        rw [isOpen_iff_mem_nhds]
        intro z hz
        have hc : ‖g β z.val - g β₀ ((u : ℂ) * t₀)‖ < ε := by
          rw [show g β z.val = φ (β, z.val) from hz]
          linarith [hφ_close (β, z.val) ⟨hβV', z.property⟩]
        filter_upwards [hcg.continuousAt.preimage_mem_nhds
          (isOpen_ball.mem_nhds (by simpa [mem_ball, dist_eq_norm] using hc))] with w hw
        have hw' : ‖g β w.val - g β₀ ((u : ℂ) * t₀)‖ < ε := by simpa [mem_ball, dist_eq_norm] using hw
        have hrt : Φ ((β, w.val), g β w.val) = 0 := by
          rw [hΦ_eq hβ1, (hgh β hβ1).2.2.1 w.val (ball_subset_ball hs_lt.le (ht_sub w.property)), sub_self]
        exact (huniq (β, w.val) (hVU ⟨hβV', w.property⟩)).2 _ hw' hrt
      have hI : ConnectedSpace (ball ((u : ℂ) * t₀) δ) :=
        (convex_ball _ _).isPreconnected.to_subtype_iff_connectedSpace.mp
          ⟨⟨⟨t_seed, hseed_mem⟩⟩, (convex_ball _ _).isPreconnected⟩
      have hSu := IsClopen.eq_univ ⟨hScl, hSop⟩ hSne
      exact (Set.eq_univ_iff_forall.mp hSu) ⟨t, htB⟩
    -- Base: 0 ∈ {u ∈ Icc 0 1 | Good u}
    have h0_good : Good 0 := by
      have ht0 : ((0 : ℝ) : ℂ) * t₀ = 0 := by simp
      obtain ⟨U, ε, φ, hUo, hUm, hε, hφd, hφa, huniq⟩ := hchart hβ₀ (mem_ball_self hr₀_pos)
      have hφ_cont := hφd.continuousOn.continuousAt (hUo.mem_nhds hUm)
      have hball_sub := Metric.isOpen_iff.mp
        (hUo.inter ((isOpen_ball.prod isOpen_ball).inter
          (hφd.continuousOn.isOpen_inter_preimage hUo
            (isOpen_ball (x := g β₀ 0) (ε := ε / 2))))) (β₀, 0)
        ⟨hUm, ⟨hβ₀, mem_ball_self hr₀_pos⟩, hUm, by simp [hφa, div_pos hε two_pos]⟩
      obtain ⟨δ, hδ, hδ_sub⟩ := hball_sub
      have hV_sub : ball β₀ δ ⊆ ball (0 : ℂ) (2 / 5) := fun β hβ =>
        (hδ_sub (by simp [Prod.dist_eq, mem_ball, dist_self, mem_ball.mp hβ, hδ])).2.1.1
      have ht_sub : ball (0 : ℂ) δ ⊆ ball (0 : ℂ) r₀ := fun t ht =>
        (hδ_sub (by simp [Prod.dist_eq, mem_ball, dist_self, mem_ball.mp ht, hδ])).2.1.2
      have hVU : ball β₀ δ ×ˢ ball (0 : ℂ) δ ⊆ U := fun p hp =>
        (hδ_sub (by simp [Prod.dist_eq, mem_ball, mem_ball.mp hp.1, mem_ball.mp hp.2])).1
      have hφ_cl : ∀ p ∈ ball β₀ δ ×ˢ ball (0 : ℂ) δ, ‖φ p - g β₀ 0‖ < ε / 2 := fun p hp => by
        have := (hδ_sub (by simp [Prod.dist_eq, mem_ball, mem_ball.mp hp.1, mem_ball.mp hp.2])).2.2.2
        simpa [mem_ball, dist_eq_norm] using this
      have hseed : ∀ β ∈ ball β₀ δ, g β 0 = φ (β, 0) := fun β hβ => by
        have hβ1 := hβ_in1 (hV_sub hβ)
        have hg0 : g β 0 = 1 := (hgh β hβ1).1
        have hrt : Φ ((β, 0), g β 0) = 0 := by
          rw [hΦ_eq hβ1, (hgh β hβ1).2.2.1 0 (mem_ball_self (hr₀_pos.trans (hsub_s (hV_sub hβ)))), sub_self]
        have hg0_eq : g β₀ 0 = 1 := (hgh β₀ hβ₀1).1
        exact (huniq (β, 0) (hVU ⟨hβ, mem_ball_self hδ⟩)).2 _ (by simp [hg0, hg0_eq, hε]) hrt
      have heq := hGood_of_match (u := 0) (by simp) isOpen_ball (mem_ball_self hδ) hδ
        hV_sub (by simpa using ht_sub) (by simpa using hVU) hφd (by simpa using huniq) hε
        (by simpa using hφ_cl) (t_seed := 0) (by simp [hδ]) hseed
      refine ⟨ball β₀ δ ×ˢ ball (0 : ℂ) δ, isOpen_ball.prod isOpen_ball,
        by simp [ht0, hδ], (hφd.mono hVU).congr (fun p hp => by simpa using heq p hp)⟩
    -- Connectedness of Icc 0 1: S := {u ∈ Icc 0 1 | Good u} is clopen in Icc 0 1!
    let S : Set (Icc (0 : ℝ) 1) := {u | Good u.val}
    have hS_ne : S.Nonempty := ⟨⟨0, by simp⟩, h0_good⟩
    have hS_op : IsOpen S := by
      rw [isOpen_iff_mem_nhds]
      rintro ⟨u, hu⟩ ⟨W, hWo, hWm, hWd⟩
      have hc : Continuous (fun v : Icc (0 : ℝ) 1 => (β₀, (v.val : ℂ) * t₀)) := by fun_prop
      filter_upwards [hc.continuousAt.preimage_mem_nhds (hWo.mem_nhds hWm)] with v hv
      exact ⟨W, hWo, hv, hWd⟩
    have hS_cl : IsClosed S := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      rintro ⟨u, hu⟩ hnot
      -- Construct a chart around (β₀, u*t₀); if ANY v ∈ S landed inside its ball, we'd propagate Good u!
      obtain ⟨U, ε, φ, hUo, hUm, hε, hφd, hφa, huniq⟩ := hchart hβ₀ (ht_in u hu)
      have hball_sub := Metric.isOpen_iff.mp
        (hUo.inter ((isOpen_ball.prod isOpen_ball).inter
          (hφd.continuousOn.isOpen_inter_preimage hUo
            (isOpen_ball (x := g β₀ ((u : ℂ) * t₀)) (ε := ε / 2))))) (β₀, (u : ℂ) * t₀)
        ⟨hUm, ⟨hβ₀, ht_in u hu⟩, hUm, by simp [hφa, div_pos hε two_pos]⟩
      obtain ⟨δ, hδ, hδ_sub⟩ := hball_sub
      have hc_t : Continuous (fun v : Icc (0 : ℝ) 1 => (v.val : ℂ) * t₀) := by fun_prop
      have hc_g : Continuous (fun v : Icc (0 : ℝ) 1 => g β₀ ((v.val : ℂ) * t₀)) :=
        ((hgh β₀ hβ₀1).2.1.continuousOn.mono
          (fun x hx => ball_subset_ball (hsub_s hβ₀).le hx)).comp_continuous hc_t
          (fun v => ht_in v.val v.property)
      filter_upwards [
        hc_t.continuousAt.preimage_mem_nhds (isOpen_ball (x := (u : ℂ) * t₀) (ε := δ) |>.mem_nhds (mem_ball_self hδ)),
        hc_g.continuousAt.preimage_mem_nhds (isOpen_ball (x := g β₀ ((u : ℂ) * t₀)) (ε := ε) |>.mem_nhds (mem_ball_self hε))
      ] with v hv_t hv_g hgv
      apply hnot
      obtain ⟨W, hWo, hWm, hWd⟩ := hgv
      have hV_sub : ball β₀ δ ⊆ ball (0 : ℂ) (2 / 5) := fun β hβ =>
        (hδ_sub (by simp [Prod.dist_eq, mem_ball, dist_self, mem_ball.mp hβ, hδ])).2.1.1
      have ht_sub : ball ((u : ℂ) * t₀) δ ⊆ ball (0 : ℂ) r₀ := fun t ht =>
        (hδ_sub (by simp [Prod.dist_eq, mem_ball, dist_self, mem_ball.mp ht, hδ])).2.1.2
      have hVU : ball β₀ δ ×ˢ ball ((u : ℂ) * t₀) δ ⊆ U := fun p hp =>
        (hδ_sub (by simp [Prod.dist_eq, mem_ball, mem_ball.mp hp.1, mem_ball.mp hp.2])).1
      have hφ_cl : ∀ p ∈ ball β₀ δ ×ˢ ball ((u : ℂ) * t₀) δ, ‖φ p - g β₀ ((u : ℂ) * t₀)‖ < ε / 2 :=
        fun p hp => by
          have := (hδ_sub (by simp [Prod.dist_eq, mem_ball, mem_ball.mp hp.1, mem_ball.mp hp.2])).2.2.2
          simpa [mem_ball, dist_eq_norm] using this
      have hgw_c : ContinuousAt (fun β : ℂ => g β ((v.val : ℂ) * t₀)) β₀ :=
        (hWd.continuousOn.continuousAt (hWo.mem_nhds hWm)).comp
          (continuousAt_id.prodMk continuousAt_const)
      obtain ⟨δ', hδ', hδ'_sub⟩ := Metric.isOpen_iff.mp
        (isOpen_ball.inter (hgw_c.preimage_mem_nhds (isOpen_ball.mem_nhds hv_g) |> fun _ =>
          isOpen_ball)) β₀ (⟨mem_ball_self hδ, mem_ball_self hδ⟩)
      have h_ev := hgw_c.preimage_mem_nhds (isOpen_ball.mem_nhds hv_g)
      obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (isOpen_ball.mem_nhds (mem_ball_self hδ)) h_ev)
      have hseed : ∀ β ∈ ball β₀ δ₂, g β ((v.val : ℂ) * t₀) = φ (β, (v.val : ℂ) * t₀) := fun β hβ => by
        have hβδ : β ∈ ball β₀ δ := (hδ₂_sub hβ).1
        have hgc : ‖g β ((v.val : ℂ) * t₀) - g β₀ ((u : ℂ) * t₀)‖ < ε := by
          simpa [mem_ball, dist_eq_norm] using (hδ₂_sub hβ).2
        have hβ1 := hβ_in1 (hV_sub hβδ)
        have hrt : Φ ((β, (v.val : ℂ) * t₀), g β ((v.val : ℂ) * t₀)) = 0 := by
          rw [hΦ_eq hβ1, (hgh β hβ1).2.2.1 _ (ball_subset_ball (hsub_s (hV_sub hβδ)).le (ht_sub hv_t)), sub_self]
        exact (huniq (β, (v.val : ℂ) * t₀) (hVU ⟨hβδ, hv_t⟩)).2 _ hgc hrt
      have hV2_sub : ball β₀ δ₂ ⊆ ball β₀ δ := fun β hβ => (hδ₂_sub hβ).1
      have heq := hGood_of_match hu isOpen_ball (mem_ball_self hδ₂_pos) hδ
        (hV2_sub.trans hV_sub) ht_sub ((Set.prod_mono hV2_sub Subset.rfl).trans hVU) hφd huniq hε
        (fun p hp => hφ_cl p ⟨hV2_sub hp.1, hp.2⟩) hv_t hseed
      exact ⟨ball β₀ δ₂ ×ˢ ball ((u : ℂ) * t₀) δ, isOpen_ball.prod isOpen_ball,
        ⟨mem_ball_self hδ₂_pos, mem_ball_self hδ⟩,
        (hφd.mono ((Set.prod_mono hV2_sub Subset.rfl).trans hVU)).congr (fun p hp => heq p hp)⟩
    haveI : ConnectedSpace (Icc (0 : ℝ) 1) :=
      (isConnected_Icc (by norm_num : (0 : ℝ) ≤ 1)).to_subtype_iff_connectedSpace.mp
        (isConnected_Icc (by norm_num))
    have h1_good : Good 1 := (Set.eq_univ_iff_forall.mp (IsClopen.eq_univ ⟨hS_cl, hS_op⟩ hS_ne)) ⟨1, by simp⟩
    obtain ⟨W, hWo, hWm, hWd⟩ := h1_good
    exact (hWd.differentiableAt (hWo.mem_nhds (by simpa using hWm))).differentiableWithinAt
  -- Now prove DifferentiableOn of H via f(β, t) = g β t - t * ∂_t g(β, t) and local_sqrt_branch!
  have hH_diff : DifferentiableOn ℂ (fun p : ℂ × ℂ => H p.1 p.2)
      (ball (0 : ℂ) (2 / 5) ×ˢ ball (0 : ℂ) r₀) := by
    let D := ball (0 : ℂ) (2 / 5) ×ˢ ball (0 : ℂ) r₀
    have hD_op : IsOpen D := isOpen_ball.prod isOpen_ball
    let f : ℂ × ℂ → ℂ := fun p => g p.1 p.2 - p.2 * deriv (g p.1) p.2
    have hf_eq (p : ℂ × ℂ) (hp : p ∈ D) :
        f p = g p.1 p.2 - p.2 * fderiv ℂ (fun q : ℂ × ℂ => g q.1 q.2) p (0, 1) := by
      have hd_g := hg_diff.differentiableAt (hD_op.mem_nhds hp)
      have hline : HasDerivAt (fun t : ℂ => (p.1, t)) (0, 1) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
      have hcomp := HasFDerivAt.comp_hasDerivAt p.2 hd_g.hasFDerivAt hline
      simp [f, hcomp.deriv]
    have hf_diff : DifferentiableOn ℂ f D := by
      have hfd : DifferentiableOn ℂ (fun p : ℂ × ℂ => fderiv ℂ (fun q : ℂ × ℂ => g q.1 q.2) p (0, 1)) D :=
        ((hg_diff.analyticOnNhd hD_op).fderiv.differentiableOn).clm_apply (differentiableOn_const (0, 1))
      exact (hg_diff.sub (differentiable_snd.differentiableOn.mul hfd)).congr (fun p hp => hf_eq p hp)
    have hf_ne (p : ℂ × ℂ) (hp : p ∈ D) : f p ≠ 0 := by
      have hβ1 := hβ_in1 hp.1
      have hs_lt := hsub_s hp.1
      have ⟨h0, hga, hgr, _, _, _, _⟩ := hgh p.1 hβ1
      exact nonvanishing_of_eq (by rw [(hF p.1 hβ1).2]; omega) hga h0 hgr p.2
        (ball_subset_ball hs_lt.le hp.2)
    intro ⟨β₀, t₀⟩ ⟨hβ₀, ht₀⟩
    have hβ₀1 := hβ_in1 hβ₀
    have ht_in (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : (u : ℂ) * t₀ ∈ ball (0 : ℂ) r₀ := by
      rw [mem_ball_zero_iff] at ht₀ ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans_lt ht₀
    have hH_loc {t : ℂ} (ht : t ∈ ball (0 : ℂ) r₀) :
        ∃ (V : Set ℂ) (δ : ℝ) (ψ : ℂ × ℂ → ℂ),
          IsOpen V ∧ β₀ ∈ V ∧ 0 < δ ∧ V ⊆ ball (0 : ℂ) (2 / 5) ∧
          ball t δ ⊆ ball (0 : ℂ) r₀ ∧ DifferentiableOn ℂ ψ (V ×ˢ ball t δ) ∧
          ψ (β₀, t) = H β₀ t ∧
          ∀ p ∈ V ×ˢ ball t δ, ψ p ^ 2 = f p ∧ ψ p ≠ 0 := by
      have hsq0 : H β₀ t ^ 2 = f (β₀, t) :=
        (hgh β₀ hβ₀1).2.2.2.2.2.2 t (ball_subset_ball (hsub_s hβ₀).le ht)
      obtain ⟨Vs, sq, hVo, hVm, h0V, hsqd, hsqa, hsq_eq⟩ := local_sqrt_branch hsq0 (hf_ne (β₀, t) ⟨hβ₀, ht⟩)
      have hpre := hD_op.inter (hf_diff.continuousOn.isOpen_inter_preimage hD_op hVo)
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hpre (β₀, t) ⟨⟨hβ₀, ht⟩, ⟨hβ₀, ht⟩, hVm⟩
      let V := ball β₀ δ
      have hVU : V ×ˢ ball t δ ⊆ D := fun p hp =>
        (hδ_sub (by simp [Prod.dist_eq, mem_ball, mem_ball.mp hp.1, mem_ball.mp hp.2])).1
      have hfm : ∀ p ∈ V ×ˢ ball t δ, f p ∈ Vs := fun p hp =>
        (hδ_sub (by simp [Prod.dist_eq, mem_ball, mem_ball.mp hp.1, mem_ball.mp hp.2])).2.2
      refine ⟨V, δ, fun p => sq (f p), isOpen_ball, mem_ball_self hδ, hδ,
        fun β hβ => (hVU ⟨hβ, mem_ball_self hδ⟩).1,
        fun x hx => (hVU ⟨mem_ball_self hδ, hx⟩).2,
        hsqd.comp (hf_diff.mono hVU) hfm, by simp [hsqa],
        fun p hp => ⟨hsq_eq _ (hfm p hp), fun hz => by
          have := hsq_eq _ (hfm p hp); rw [hz, zero_pow two_ne_zero] at this; exact hf_ne p (hVU hp) this.symm⟩⟩
    let HGood : ℝ → Prop := fun u =>
      ∃ (W : Set (ℂ × ℂ)), IsOpen W ∧ (β₀, (u : ℂ) * t₀) ∈ W ∧
        DifferentiableOn ℂ (fun p : ℂ × ℂ => H p.1 p.2) W
    have hH_match {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
        {V : Set ℂ} {δ : ℝ} (hδ : 0 < δ) (hVs : V ⊆ ball (0 : ℂ) (2 / 5))
        (hTs : ball ((u : ℂ) * t₀) δ ⊆ ball (0 : ℂ) r₀)
        {ψ : ℂ × ℂ → ℂ} (hψd : DifferentiableOn ℂ ψ (V ×ˢ ball ((u : ℂ) * t₀) δ))
        (hψsq : ∀ p ∈ V ×ˢ ball ((u : ℂ) * t₀) δ, ψ p ^ 2 = f p ∧ ψ p ≠ 0)
        {t_seed : ℂ} (hseed : t_seed ∈ ball ((u : ℂ) * t₀) δ)
        (hseed_eq : ∀ β ∈ V, H β t_seed = ψ (β, t_seed)) :
        ∀ p ∈ V ×ˢ ball ((u : ℂ) * t₀) δ, H p.1 p.2 = ψ p := by
      rintro ⟨β, t⟩ ⟨hβV, htB⟩
      have hβ1 := hβ_in1 (hVs hβV)
      have hs_lt := hsub_s (hVs hβV)
      let S : Set (ball ((u : ℂ) * t₀) δ) := {z | H β z.val = ψ (β, z.val)}
      have hSne : S.Nonempty := ⟨⟨t_seed, hseed⟩, hseed_eq β hβV⟩
      have hcH : Continuous (fun z : ball ((u : ℂ) * t₀) δ => H β z.val) :=
        ((hgh β hβ1).2.2.2.2.2.1.continuousOn.mono
          (fun x hx => ball_subset_ball hs_lt.le (hTs hx))).comp_continuous
          continuous_subtype_val (fun z => z.property)
      have hcψ : Continuous (fun z : ball ((u : ℂ) * t₀) δ => ψ (β, z.val)) :=
        hψd.continuousOn.comp_continuous
          (continuous_const.prodMk continuous_subtype_val) (fun z => ⟨hβV, z.property⟩)
      have hScl : IsClosed S := isClosed_eq hcH hcψ
      have hSop : IsOpen S := by
        rw [isOpen_iff_mem_nhds]
        intro z hz
        have hpos : 0 < ‖ψ (β, z.val)‖ := norm_pos_iff.mpr (hψsq _ ⟨hβV, z.property⟩).2
        have hd_c : Continuous (fun w : ball ((u : ℂ) * t₀) δ => H β w.val - ψ (β, w.val)) := hcH.sub hcψ
        filter_upwards [hd_c.continuousAt.preimage_mem_nhds
          (isOpen_ball (x := 0) (ε := ‖ψ (β, z.val)‖) |>.mem_nhds (by simp [hz, hpos])),
          hcψ.continuousAt.preimage_mem_nhds
          (isOpen_ball (x := ψ (β, z.val)) (ε := ‖ψ (β, z.val)‖ / 2) |>.mem_nhds (mem_ball_self (by linarith)))]
          with w hw1 hw2
        have hsqw : H β w.val ^ 2 = ψ (β, w.val) ^ 2 := by
          rw [(hgh β hβ1).2.2.2.2.2.2 w.val (ball_subset_ball hs_lt.le (hTs w.property)),
            (hψsq (β, w.val) ⟨hβV, w.property⟩).1]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqw with h | h
        · exact h
        · exfalso
          have h1 : ‖H β w.val - ψ (β, w.val)‖ < ‖ψ (β, z.val)‖ := by simpa [mem_ball, dist_eq_norm] using hw1
          have h2 : ‖ψ (β, w.val) - ψ (β, z.val)‖ < ‖ψ (β, z.val)‖ / 2 := by simpa [mem_ball, dist_eq_norm] using hw2
          rw [h, show -ψ (β, w.val) - ψ (β, w.val) = -(2 * ψ (β, w.val)) by ring,
            norm_neg, norm_mul, Complex.norm_ofNat] at h1
          linarith [norm_sub_norm_le (ψ (β, z.val)) (ψ (β, w.val))]
      haveI : ConnectedSpace (ball ((u : ℂ) * t₀) δ) :=
        (convex_ball _ _).isPreconnected.to_subtype_iff_connectedSpace.mp
          ⟨⟨⟨t_seed, hseed⟩⟩, (convex_ball _ _).isPreconnected⟩
      exact (Set.eq_univ_iff_forall.mp (IsClopen.eq_univ ⟨hScl, hSop⟩ hSne)) ⟨t, htB⟩
    have h0_H : HGood 0 := by
      obtain ⟨V, δ, ψ, hVo, hVm, hδ, hVs, hTs, hψd, hψa, hψsq⟩ := hH_loc (mem_ball_self hr₀_pos)
      have hψ0 : ψ (β₀, 0) = 1 := hψa.trans (hgh β₀ hβ₀1).2.2.2.1
      have h_ev := (hψd.continuousOn.continuousAt ((hVo.prod isOpen_ball).mem_nhds ⟨hVm, mem_ball_self hδ⟩)).comp
        (continuousAt_id.prodMk continuousAt_const)
      obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.mem_nhds_iff.mp
        (Filter.inter_mem (hVo.mem_nhds hVm)
          (h_ev.preimage_mem_nhds (isOpen_ball (x := 1) (ε := 1) |>.mem_nhds (by simp [hψ0]))))
      have hseed : ∀ β ∈ ball β₀ δ₂, H β 0 = ψ (β, 0) := fun β hβ => by
        have hβV : β ∈ V := (hδ₂_sub hβ).1
        have hβ1 := hβ_in1 (hVs hβV)
        have h1 : ‖ψ (β, 0) - 1‖ < 1 := by simpa [mem_ball, dist_eq_norm] using (hδ₂_sub hβ).2
        have hsq : ψ (β, 0) ^ 2 = 1 ^ 2 := by
          rw [(hψsq (β, 0) ⟨hβV, mem_ball_self hδ⟩).1, ← (hgh β hβ1).2.2.2.2.2.2 0
            (mem_ball_self (hr₀_pos.trans (hsub_s (hVs hβV)))), (hgh β hβ1).2.2.2.1]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
        · rw [(hgh β hβ1).2.2.2.1, h]
        · rw [h] at h1; norm_num at h1
      have hV2_sub : ball β₀ δ₂ ⊆ V := fun β hβ => (hδ₂_sub hβ).1
      have heq := hH_match (u := 0) (by simp) hδ (hV2_sub.trans hVs) (by simpa using hTs)
        (hψd.mono (Set.prod_mono hV2_sub Subset.rfl)) (fun p hp => hψsq p ⟨hV2_sub hp.1, hp.2⟩)
        (t_seed := 0) (by simp [hδ]) hseed
      exact ⟨ball β₀ δ₂ ×ˢ ball (0 : ℂ) δ, isOpen_ball.prod isOpen_ball,
        by simp [hδ, hδ₂], (hψd.mono (Set.prod_mono hV2_sub Subset.rfl)).congr (fun p hp => by simpa using heq p hp)⟩
    let S : Set (Icc (0 : ℝ) 1) := {u | HGood u.val}
    have hS_ne : S.Nonempty := ⟨⟨0, by simp⟩, h0_H⟩
    have hS_op : IsOpen S := by
      rw [isOpen_iff_mem_nhds]
      rintro ⟨u, hu⟩ ⟨W, hWo, hWm, hWd⟩
      have hc : Continuous (fun v : Icc (0 : ℝ) 1 => (β₀, (v.val : ℂ) * t₀)) := by fun_prop
      filter_upwards [hc.continuousAt.preimage_mem_nhds (hWo.mem_nhds hWm)] with v hv
      exact ⟨W, hWo, hv, hWd⟩
    have hS_cl : IsClosed S := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      rintro ⟨u, hu⟩ hnot
      obtain ⟨V, δ, ψ, hVo, hVm, hδ, hVs, hTs, hψd, hψa, hψsq⟩ := hH_loc (ht_in u hu)
      have hc_t : Continuous (fun v : Icc (0 : ℝ) 1 => (v.val : ℂ) * t₀) := by fun_prop
      have hc_H : Continuous (fun v : Icc (0 : ℝ) 1 => H β₀ ((v.val : ℂ) * t₀)) :=
        ((hgh β₀ hβ₀1).2.2.2.2.2.1.continuousOn.mono
          (fun x hx => ball_subset_ball (hsub_s hβ₀).le hx)).comp_continuous hc_t
          (fun v => ht_in v.val v.property)
      have hc_ψ : Continuous (fun v : Icc (0 : ℝ) 1 => ψ (β₀, (v.val : ℂ) * t₀)) := by
        -- only needed locally near u
        exact continuous_const
      have hpos : 0 < ‖H β₀ ((u : ℂ) * t₀)‖ := norm_pos_iff.mpr (by rw [← hψa]; exact (hψsq _ ⟨hVm, mem_ball_self hδ⟩).2)
      have hψ_at : ContinuousAt (fun v : Icc (0 : ℝ) 1 => ψ (β₀, (v.val : ℂ) * t₀)) ⟨u, hu⟩ :=
        (hψd.continuousOn.continuousAt ((hVo.prod isOpen_ball).mem_nhds ⟨hVm, mem_ball_self hδ⟩)).comp
          (continuousAt_const.prodMk hc_t.continuousAt)
      filter_upwards [
        hc_t.continuousAt.preimage_mem_nhds (isOpen_ball (x := (u : ℂ) * t₀) (ε := δ) |>.mem_nhds (mem_ball_self hδ)),
        (hc_H.continuousAt.sub hψ_at).preimage_mem_nhds
          (isOpen_ball (x := 0) (ε := ‖H β₀ ((u : ℂ) * t₀)‖ / 2) |>.mem_nhds (by simp [hψa, hpos])),
        hc_H.continuousAt.preimage_mem_nhds
          (isOpen_ball (x := H β₀ ((u : ℂ) * t₀)) (ε := ‖H β₀ ((u : ℂ) * t₀)‖ / 4) |>.mem_nhds (mem_ball_self (by linarith)))
      ] with v hv_t hv_diff hv_H hgv
      apply hnot
      obtain ⟨W, hWo, hWm, hWd⟩ := hgv
      have hH_ev := (hWd.continuousOn.continuousAt (hWo.mem_nhds hWm)).comp
        (continuousAt_id.prodMk continuousAt_const)
      have hψ_ev := (hψd.continuousOn.continuousAt ((hVo.prod isOpen_ball).mem_nhds ⟨hVm, hv_t⟩)).comp
        (continuousAt_id.prodMk continuousAt_const)
      have h_d1 : ‖H β₀ ((v.val : ℂ) * t₀) - ψ (β₀, (v.val : ℂ) * t₀)‖ < ‖H β₀ ((u : ℂ) * t₀)‖ / 2 := by
        simpa [mem_ball, dist_eq_norm] using hv_diff
      have h_d2 : ‖H β₀ ((v.val : ℂ) * t₀) - H β₀ ((u : ℂ) * t₀)‖ < ‖H β₀ ((u : ℂ) * t₀)‖ / 4 := by
        simpa [mem_ball, dist_eq_norm] using hv_H
      have h_lt : ‖H β₀ ((v.val : ℂ) * t₀) - ψ (β₀, (v.val : ℂ) * t₀)‖ < ‖ψ (β₀, (v.val : ℂ) * t₀)‖ := by
        linarith [norm_sub_norm_le (H β₀ ((u : ℂ) * t₀)) (H β₀ ((v.val : ℂ) * t₀)),
          norm_sub_norm_le (H β₀ ((v.val : ℂ) * t₀)) (ψ (β₀, (v.val : ℂ) * t₀))]
      obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.mem_nhds_iff.mp
        (Filter.inter_mem (hVo.mem_nhds hVm)
          ((hH_ev.sub hψ_ev).preimage_mem_nhds
            (isOpen_ball (x := H β₀ ((v.val : ℂ) * t₀) - ψ (β₀, (v.val : ℂ) * t₀))
              (ε := (‖ψ (β₀, (v.val : ℂ) * t₀)‖ - ‖H β₀ ((v.val : ℂ) * t₀) - ψ (β₀, (v.val : ℂ) * t₀)‖) / 2)
              |>.mem_nhds (mem_ball_self (by linarith))))
          |> fun h => Filter.inter_mem h
            (hψ_ev.preimage_mem_nhds
              (isOpen_ball (x := ψ (β₀, (v.val : ℂ) * t₀))
                (ε := (‖ψ (β₀, (v.val : ℂ) * t₀)‖ - ‖H β₀ ((v.val : ℂ) * t₀) - ψ (β₀, (v.val : ℂ) * t₀)‖) / 4)
                |>.mem_nhds (mem_ball_self (by linarith)))))
      have hseed : ∀ β ∈ ball β₀ δ₂, H β ((v.val : ℂ) * t₀) = ψ (β, (v.val : ℂ) * t₀) := fun β hβ => by
        have hβV : β ∈ V := (hδ₂_sub hβ).1.1
        have hβ1 := hβ_in1 (hVs hβV)
        have hsq : H β ((v.val : ℂ) * t₀) ^ 2 = ψ (β, (v.val : ℂ) * t₀) ^ 2 := by
          rw [(hgh β hβ1).2.2.2.2.2.2 _ (ball_subset_ball (hsub_s (hVs hβV)).le (hTs hv_t)),
            (hψsq (β, (v.val : ℂ) * t₀) ⟨hβV, hv_t⟩).1]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
        · exact h
        · exfalso
          have ha1 : ‖(H β ((v.val : ℂ) * t₀) - ψ (β, (v.val : ℂ) * t₀)) -
              (H β₀ ((v.val : ℂ) * t₀) - ψ (β₀, (v.val : ℂ) * t₀))‖ <
              (‖ψ (β₀, (v.val : ℂ) * t₀)‖ - ‖H β₀ ((v.val : ℂ) * t₀) - ψ (β₀, (v.val : ℂ) * t₀)‖) / 2 := by
            simpa [mem_ball, dist_eq_norm] using (hδ₂_sub hβ).1.2
          have ha2 : ‖ψ (β, (v.val : ℂ) * t₀) - ψ (β₀, (v.val : ℂ) * t₀)‖ <
              (‖ψ (β₀, (v.val : ℂ) * t₀)‖ - ‖H β₀ ((v.val : ℂ) * t₀) - ψ (β₀, (v.val : ℂ) * t₀)‖) / 4 := by
            simpa [mem_ball, dist_eq_norm] using (hδ₂_sub hβ).2
          rw [h, show -ψ (β, (v.val : ℂ) * t₀) - ψ (β, (v.val : ℂ) * t₀) = -(2 * ψ (β, (v.val : ℂ) * t₀)) by ring] at ha1
          have htri1 : 2 * ‖ψ (β, (v.val : ℂ) * t₀)‖ ≤
              ‖-(2 * ψ (β, (v.val : ℂ) * t₀)) - (H β₀ ((v.val : ℂ) * t₀) - ψ (β₀, (v.val : ℂ) * t₀))‖ +
              ‖H β₀ ((v.val : ℂ) * t₀) - ψ (β₀, (v.val : ℂ) * t₀)‖ := by
            calc 2 * ‖ψ (β, (v.val : ℂ) * t₀)‖ = ‖-(2 * ψ (β, (v.val : ℂ) * t₀))‖ := by
                  rw [norm_neg, norm_mul, Complex.norm_ofNat]
              _ ≤ _ := norm_le_norm_sub_add _ _
          linarith [norm_sub_norm_le (ψ (β₀, (v.val : ℂ) * t₀)) (ψ (β, (v.val : ℂ) * t₀))]
      have hV2_sub : ball β₀ δ₂ ⊆ V := fun β hβ => (hδ₂_sub hβ).1.1
      have heq := hH_match hu hδ (hV2_sub.trans hVs) hTs
        (hψd.mono (Set.prod_mono hV2_sub Subset.rfl)) (fun p hp => hψsq p ⟨hV2_sub hp.1, hp.2⟩)
        hv_t hseed
      exact ⟨ball β₀ δ₂ ×ˢ ball ((u : ℂ) * t₀) δ, isOpen_ball.prod isOpen_ball,
        ⟨mem_ball_self hδ₂, mem_ball_self hδ⟩,
        (hψd.mono (Set.prod_mono hV2_sub Subset.rfl)).congr (fun p hp => heq p hp)⟩
    haveI : ConnectedSpace (Icc (0 : ℝ) 1) :=
      (isConnected_Icc (by norm_num : (0 : ℝ) ≤ 1)).to_subtype_iff_connectedSpace.mp
        (isConnected_Icc (by norm_num))
    obtain ⟨W, hWo, hWm, hWd⟩ := (Set.eq_univ_iff_forall.mp (IsClopen.eq_univ ⟨hS_cl, hS_op⟩ hS_ne)) ⟨1, by simp⟩
    exact (hWd.differentiableAt (hWo.mem_nhds (by simpa using hWm))).differentiableWithinAt
  exact ⟨hg_diff, hH_diff⟩

end ScaledInverseSeries

open ScaledInverseSeries

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro n hn F g H hF hFdiff hgh
  set r₀ : ℝ := (3 / 5 : ℝ) ^ (1 / (n : ℝ)) with hr₀_def
  set r₁ : ℝ := r₀ / 2 with hr₁_def
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos (by norm_num) _
  have hr₁_pos : 0 < r₁ := half_pos hr₀_pos
  have hr₁_lt : r₁ < r₀ := half_lt_self hr₀_pos
  have hsub_s {β : ℂ} (hβ : β ∈ ball (0 : ℂ) (2 / 5)) :
      r₀ < (1 / (1 - ‖β‖)) ^ (-(1 / (n : ℝ))) := by
    have hβ1 : ‖β‖ < 2 / 5 := by simpa [mem_ball_zero_iff] using hβ
    rw [radius_eq (by linarith)]
    exact Real.rpow_lt_rpow (by norm_num) (by linarith) (by positivity)
  have hβ_in1 {β : ℂ} (hβ : β ∈ ball (0 : ℂ) (2 / 5)) : β ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff] at hβ ⊢; linarith
  have ⟨_, hH_diff⟩ := diff_g_and_H hn hF hFdiff hgh
  have hH_ana : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => H p.1 p.2)
      (ball (0 : ℂ) (2 / 5) ×ˢ ball (0 : ℂ) r₀) :=
    hH_diff.analyticOnNhd (isOpen_ball.prod isOpen_ball)
  -- Define h k β as the Cauchy integral coefficient on the circle |t| = r₁
  let h : ℕ → ℂ → ℂ := fun k β =>
    (2 * Real.pi * Complex.I)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (((r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k)⁻¹ *
          H β ((r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  refine ⟨h, ?_, ?_, ?_⟩
  -- 1. DifferentiableOn ℂ (h (j+2)) (ball 0 (2/5)) via differentiating under the integral
  · intro j β₀ hβ₀
    let k := j + 2
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_ball β₀ hβ₀
    let δ' := δ / 2
    have hδ'_pos : 0 < δ' := half_pos hδ_pos
    have hcb_sub : closedBall β₀ δ' ⊆ ball (0 : ℂ) (2 / 5) :=
      (closedBall_subset_ball (half_lt_self hδ_pos)).trans hδ_sub
    let γ : ℝ → ℂ := fun θ => (r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hγ_mem (θ : ℝ) : γ θ ∈ ball (0 : ℂ) r₀ := by
      rw [mem_ball_zero_iff]
      simp only [γ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₁_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr₁_lt
    have hγ_ne (θ : ℝ) : γ θ ≠ 0 := by
      simp only [γ, ne_eq, mul_eq_zero, Complex.ofReal_eq_zero, Complex.exp_ne_zero, or_false]
      exact hr₁_pos.ne'
    let K := closedBall β₀ δ' ×ˢ Icc (0 : ℝ) (2 * Real.pi)
    have hK_cp : IsCompact K := isCompact_closedBall.prod isCompact_Icc
    let dH : ℂ × ℝ → ℂ := fun p => (γ p.2 ^ k)⁻¹ * fderiv ℂ (fun q : ℂ × ℂ => H q.1 q.2) (p.1, γ p.2) (1, 0)
    have hdH_cont : ContinuousOn dH K := by
      refine ContinuousOn.mul ?_ ?_
      · exact ((continuous_const.mul (Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const))).pow k).inv₀
          (fun p _ => pow_ne_zero k (hγ_ne p.2)) |>.continuousOn
      · have hfc := hH_ana.fderiv.continuousOn.comp
          (continuous_fst.prodMk (continuous_const.mul (Complex.continuous_exp.comp
            (Complex.continuous_ofReal.mul continuous_const)))).continuousOn
          (fun p hp => ⟨hcb_sub hp.1, hγ_mem p.2⟩)
        exact hfc.clm_apply continuousOn_const
    obtain ⟨M, hM⟩ := hK_cp.exists_bound_of_continuousOn hdH_cont
    have hF_hd : HasDerivAt (fun β => ∫ θ in (0 : ℝ)..(2 * Real.pi), (γ θ ^ k)⁻¹ * H β (γ θ))
        (∫ θ in (0 : ℝ)..(2 * Real.pi), dH (β₀, θ)) β₀ := by
      refine intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun β θ => (γ θ ^ k)⁻¹ * H β (γ θ))
        (F' := fun β θ => dH (β, θ))
        (bound := fun _ => max M 0)
        (s := ball β₀ δ') (isOpen_ball.mem_nhds (mem_ball_self hδ'_pos)) ?_ ?_ ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun β =>
          (((continuous_const.mul (Complex.continuous_exp.comp
            (Complex.continuous_ofReal.mul continuous_const))).pow k).inv₀
            (fun θ => pow_ne_zero k (hγ_ne θ))).aestronglyMeasurable.mul
            ((hH_ana.continuousOn.comp
              (continuous_const.prodMk (continuous_const.mul (Complex.continuous_exp.comp
                (Complex.continuous_ofReal.mul continuous_const)))).continuousOn
              (fun θ _ => ⟨hβ₀, hγ_mem θ⟩)).aestronglyMeasurable measurableSet_uIoc)
      · refine ContinuousOn.intervalIntegrable ?_
        have hcc : Continuous (fun θ : ℝ => γ θ) :=
          continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
        exact ((hcc.pow k).inv₀ (fun θ => pow_ne_zero k (hγ_ne θ))).continuousOn.mul
          (hH_ana.continuousOn.comp (continuous_const.prodMk hcc).continuousOn
            (fun θ _ => ⟨hβ₀, hγ_mem θ⟩))
      · exact (hdH_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun θ hθ => ⟨mem_closedBall_self hδ'_pos.le, by
            rw [uIoc_of_le Real.two_pi_pos.le] at hθ; exact ⟨hθ.1.le, hθ.2⟩⟩)).aestronglyMeasurable measurableSet_uIoc
      · refine ae_of_all _ fun θ hθ β hβ => ?_
        rw [uIoc_of_le Real.two_pi_pos.le] at hθ
        exact (hM (β, θ) ⟨ball_subset_closedBall hβ, hθ.1.le, hθ.2⟩).trans (le_max_left _ _)
      · exact intervalIntegrable_const
      · refine ae_of_all _ fun θ _ β hβ => ?_
        have hd := (hH_diff.differentiableAt ((isOpen_ball.prod isOpen_ball).mem_nhds
          ⟨hcb_sub (ball_subset_closedBall hβ), hγ_mem θ⟩)).hasFDerivAt
        have hcomp := hd.comp_hasDerivAt β ((hasDerivAt_id' β).prodMk (hasDerivAt_const β (γ θ)))
        exact hcomp.const_mul (γ θ ^ k)⁻¹
    exact (hF_hd.const_mul (2 * Real.pi * Complex.I)⁻¹).differentiableAt.differentiableWithinAt
  -- Helpers for steps 2 & 3: identify h k β with iteratedDeriv k (H β) 0 / k!
  have hh_eq (β : ℂ) (hβ : β ∈ ball (0 : ℂ) (2 / 5)) (k : ℕ) :
      h k β = (k.factorial : ℂ)⁻¹ * iteratedDeriv k (H β) 0 := by
    have hs_lt := hsub_s hβ
    have hH_b : DifferentiableOn ℂ (H β) (closedBall (0 : ℂ) r₁) :=
      (hgh β (hβ_in1 hβ)).2.2.2.2.2.1.differentiableOn.mono
        (closedBall_subset_ball (hr₁_lt.trans hs_lt))
    have hci := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (s := ∅) countable_empty (mem_ball_self hr₁_pos) hH_b
    have hpow := (hH_b.hasFPowerSeriesOnBall hr₁_pos).iteratedDeriv_eq
    have hci_k := hH_b.cauchy_integral_formula_iteratedDeriv hr₁_pos k
    have hpar : (∮ t in C(0, r₁), (t ^ (k + 1))⁻¹ * H β t) =
        Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (((r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k)⁻¹ *
            H β ((r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      simp only [circleIntegral, deriv_circleMap, circleMap, zero_add]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have he : (r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := by
        simp [hr₁_pos.ne', Complex.exp_ne_zero]
      rw [pow_succ]; field_simp [he]; ring
    simp only [h]
    rw [show (2 * Real.pi * Complex.I)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (((r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k)⁻¹ *
            H β ((r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        (2 * Real.pi * Complex.I)⁻¹ * ∮ t in C(0, r₁), (t ^ (k + 1))⁻¹ * H β t by
      rw [hpar]; ring]
    simpa [smul_eq_mul, div_eq_inv_mul] using hci_k
  -- 2. Summable for β ∈ closedBall 0 (1/3) and ρ > 3/2
  · intro β hβ ρ hρ
    have hβ25 : β ∈ ball (0 : ℂ) (2 / 5) := by
      rw [mem_ball_zero_iff]; rw [mem_closedBall_zero_iff] at hβ; linarith
    have hβ1 := hβ_in1 hβ25
    have hρ_pos : 0 < ρ := by linarith
    set s := (1 / (1 - ‖β‖)) ^ (-(1 / (n : ℝ)))
    have ht_lt : ρ ^ (-(1 / (n : ℝ))) < s := by
      have h1 : 1 - ‖β‖ ≥ 2 / 3 := by rw [mem_closedBall_zero_iff] at hβ; linarith
      rw [show s = (1 - ‖β‖) ^ (1 / (n : ℝ)) from radius_eq (by rw [mem_closedBall_zero_iff] at hβ; linarith)]
      have h2 : ρ ^ (-(1 / (n : ℝ))) < (3 / 2 : ℝ) ^ (-(1 / (n : ℝ))) :=
        Real.rpow_lt_rpow_of_exponent_neg (by norm_num) hρ (by positivity)
      have h3 : (3 / 2 : ℝ) ^ (-(1 / (n : ℝ))) = (2 / 3 : ℝ) ^ (1 / (n : ℝ)) := by
        rw [show (3 / 2 : ℝ) = (2 / 3 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
          ← Real.rpow_neg (by norm_num), neg_neg]
      exact h2.trans_le (h3.symm ▸ Real.rpow_le_rpow (by norm_num) h1 (by positivity))
    have h_ana := (hgh β hβ1).2.2.2.2.2.1
    have h_fps := h_ana.differentiableOn.hasFPowerSeriesOnBall (Real.rpow_pos_of_pos hρ_pos _ |>.trans ht_lt)
    have h_sum := (h_fps.summable_norm_apply (show ‖((ρ ^ (-(1 / (n : ℝ))) : ℝ) : ℂ)‖ < s by
      simp [Real.rpow_pos_of_pos hρ_pos _ |>.le, ht_lt]))
    have h_shift := h_sum.comp_injective (Nat.succ_injective.comp Nat.succ_injective)
    refine h_shift.congr fun j => ?_
    have heq := hh_eq β hβ25 (j + 2)
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos hρ_pos _).le,
      ← rpow_neg_div_pow hρ_pos n (j + 2)]
    simp [norm_pow, Real.norm_of_nonneg (Real.rpow_pos_of_pos hρ_pos _).le, div_eq_inv_mul]
  -- 3. Power series identity for β ∈ closedBall 0 (1/3), ρ > 3/2, θ : ℝ
  · intro β hβ ρ hρ θ
    have hβ25 : β ∈ ball (0 : ℂ) (2 / 5) := by
      rw [mem_ball_zero_iff]; rw [mem_closedBall_zero_iff] at hβ; linarith
    have hβ1 := hβ_in1 hβ25
    have hρ_pos : 0 < ρ := by linarith
    set s := (1 / (1 - ‖β‖)) ^ (-(1 / (n : ℝ)))
    set t : ℂ := (ρ ^ (-(1 / (n : ℝ))) : ℝ) * Complex.exp (-Complex.I * (θ : ℂ))
    have ht_norm : ‖t‖ = ρ ^ (-(1 / (n : ℝ))) := by
      simp only [t, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos hρ_pos _).le,
        show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have ht_lt : ‖t‖ < s := by
      rw [ht_norm]
      have h1 : 1 - ‖β‖ ≥ 2 / 3 := by rw [mem_closedBall_zero_iff] at hβ; linarith
      rw [show s = (1 - ‖β‖) ^ (1 / (n : ℝ)) from radius_eq (by rw [mem_closedBall_zero_iff] at hβ; linarith)]
      have h2 : ρ ^ (-(1 / (n : ℝ))) < (3 / 2 : ℝ) ^ (-(1 / (n : ℝ))) :=
        Real.rpow_lt_rpow_of_exponent_neg (by norm_num) hρ (by positivity)
      have h3 : (3 / 2 : ℝ) ^ (-(1 / (n : ℝ))) = (2 / 3 : ℝ) ^ (1 / (n : ℝ)) := by
        rw [show (3 / 2 : ℝ) = (2 / 3 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
          ← Real.rpow_neg (by norm_num), neg_neg]
      exact h2.trans_le (h3.symm ▸ Real.rpow_le_rpow (by norm_num) h1 (by positivity))
    have h_ana := (hgh β hβ1).2.2.2.2.2.1
    have h_fps := h_ana.differentiableOn.hasFPowerSeriesOnBall ((norm_nonneg t).trans_lt ht_lt)
    have h_hs := h_fps.hasSum (by simpa [mem_ball_zero_iff] using ht_lt)
    have h_ts := h_hs.tsum_eq.symm
    rw [h_ts]
    rw [h_hs.summable.tsum_eq_zero_add, (h_hs.summable.comp_injective Nat.succ_injective).tsum_eq_zero_add]
    have h0 : h 0 β = 1 := by rw [hh_eq β hβ25 0]; simp [(hgh β hβ1).2.2.2.1]
    have h1 : h 1 β = 0 := by rw [hh_eq β hβ25 1]; simp [(hgh β hβ1).2.2.2.2.1]
    have hterm (k : ℕ) : (h k β) * t ^ k =
        (k.factorial : ℂ)⁻¹ * iteratedDeriv k (H β) 0 * t ^ k := by rw [hh_eq β hβ25 k]
    simp only [zero_add, pow_zero, mul_one, pow_one,
      show iteratedDeriv 0 (H β) 0 = 1 from (hgh β hβ1).2.2.2.1,
      show iteratedDeriv 1 (H β) 0 = 0 by simp [(hgh β hβ1).2.2.2.2.1],
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, zero_mul, add_zero]
    congr 1
    refine tsum_congr fun j => ?_
    rw [← hterm (j + 2)]
    simp only [t, mul_pow, ← Complex.exp_nat_mul]
    have hp1 : (((ρ ^ (-(1 / (n : ℝ))) : ℝ) : ℂ)) ^ (j + 2) =
        ((ρ ^ (-((j + 2 : ℕ) : ℝ) / (n : ℝ)) : ℝ) : ℂ) := by
      exact_mod_cast rpow_neg_div_pow hρ_pos n (j + 2)
    have hp2 : ((j + 2 : ℕ) : ℂ) * (-Complex.I * (θ : ℂ)) =
        -Complex.I * ((((j + 2 : ℕ) : ℝ) * θ : ℝ) : ℂ) := by push_cast; ring
    rw [hp1, hp2, mul_assoc]

end
