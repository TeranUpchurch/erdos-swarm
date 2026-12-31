import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Source: proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H4.R1.H1.R1.H4.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.lean
-- Credit: @codex (gpt-6.2-astra) for Child0, Child1, and ConditionalDescent engine; exact n=14 cert rows generated here.

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2_Aux
open Polynomial MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
def H1 : Prop :=
  ∀ (m : ℕ) (ξ : Fin m → ℂ) (A : ℝ), 0 < A → (∑ j, ξ j)=0 →
      (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
      ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖)) ≤
      ENNReal.ofReal ((913/500:ℝ)*A) → (∀ i, ‖ξ i‖ ≤ A) ∧ (∑ i, ‖ξ i‖) ≤ (1000/433)*A
def H2 : Prop :=
  ∀ (m : ℕ), (0 < m) → ∀ (ξ : Fin (m+1) → ℂ), (∑ j, ξ j)=0 →
      ∀ (i : Fin (m+1)) (A l b s : ℝ), 0 < A → l*A ≤ ‖ξ i‖ →
      0 ≤ b → b < 1 → 0 ≤ s → 1 ≤((m:ℝ)+1)*(b/(1+(m:ℝ)*b))*l+(1-b)*s →
      (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
      ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖)) ≤
      ENNReal.ofReal ((913/500:ℝ)*A) → (let η : Fin m → ℂ := fun j => ξ (i.succAbove j)+ξ i/(m:ℂ); (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
      ((∑ j, ‖1/(z-η j)‖) - ‖∑ j, (1/(z-η j))‖)) ≤
      ENNReal.ofReal ((913/500:ℝ)*(s*A)))
end
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2_Aux


namespace Child0
namespace Erdos114H2Proof
open MeasureTheory Filter Set Complex
open scoped Topology ENNReal
section AffineInvariance
private lemma det_complex_smul (c : ℂ) :
    ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ).det = ‖c‖ ^ 2 := by
  change LinearMap.det (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :
    ℂ →ₗ[ℝ] ℂ) = ‖c‖ ^ 2
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  have h0 : (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
      (Complex.basisOneI 0) = c := by
    simp [Complex.coe_basisOneI]
  have h1 : (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
      (Complex.basisOneI 1) = c * Complex.I := by
    simp [Complex.coe_basisOneI]
  simp only [LinearMap.toMatrix_apply, h0, h1, Complex.coe_basisOneI_repr,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring
private noncomputable def f2 (t : ℝ) (a b z : ℂ) : ℝ :=
  ‖1 / (z - a)‖ + t * ‖1 / (z - b)‖ - ‖1 / (z - a) + (t : ℂ) * (1 / (z - b))‖
private lemma f2_nonneg {t : ℝ} (ht : 0 ≤ t) (a b z : ℂ) : 0 ≤ f2 t a b z := by
  unfold f2
  have htri := norm_add_le (1 / (z - a)) ((t : ℂ) * (1 / (z - b)))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht] at htri
  linarith
private lemma measurable_f2 (t : ℝ) (a b : ℂ) : Measurable (fun z : ℂ => f2 t a b z) := by
  unfold f2
  fun_prop
private noncomputable def E2 (t : ℝ) (a b : ℂ) : ℝ≥0∞ :=
  (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal (f2 t a b z)
private lemma E2_self {t : ℝ} (ht : 0 ≤ t) (a : ℂ) : E2 t a a = 0 := by
  unfold E2
  have hf : ∀ z : ℂ, f2 t a a z = 0 := by
    intro z
    unfold f2
    have h1 : (1 : ℂ) / (z - a) + (t : ℂ) * (1 / (z - a)) = ((1 + t : ℝ) : ℂ) * (1 / (z - a)) := by
      push_cast; ring
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    ring
  simp [hf]
private lemma hasFDerivAt_of_hasDerivAt_complex {f : ℂ → ℂ} {c z : ℂ}
    (hf : HasDerivAt f c z) :
    HasFDerivAt f ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) z := by
  have h1 : HasFDerivAt f (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c) z := hf.hasFDerivAt
  have heq : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c) =
      c • ContinuousLinearMap.id ℂ ℂ := by
    ext
    simp [mul_comm]
  rw [heq] at h1
  exact h1.restrictScalars ℝ
private lemma E2_scale {t : ℝ} (ht : 0 ≤ t) (a b : ℂ) :
    E2 t a b = ENNReal.ofReal ‖b - a‖ * E2 t 0 1 := by
  by_cases hab : b = a
  · subst hab
    simp [E2_self ht]
  · set c : ℂ := b - a
    have hc : c ≠ 0 := sub_ne_zero.mpr hab
    have hc_norm : 0 < ‖c‖ := norm_pos_iff.mpr hc
    let T : ℂ → ℂ := fun w => a + c * w
    have hT_img : T '' Set.univ = Set.univ := by
      ext z
      simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
      refine ⟨c⁻¹ * (z - a), ?_⟩
      dsimp [T]
      rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul, add_sub_cancel]
    have hT_inj : Set.InjOn T Set.univ := by
      intro x _ y _ hxy
      dsimp [T] at hxy
      exact mul_left_cancel₀ hc (add_left_cancel hxy)
    have hT_deriv : ∀ w ∈ (Set.univ : Set ℂ),
        HasFDerivWithinAt T ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) Set.univ w := by
      intro w _
      have hd : HasDerivAt T c w := by
        simpa [T, mul_one] using ((hasDerivAt_id w).const_mul c).const_add a
      exact (hasFDerivAt_of_hasDerivAt_complex hd).hasFDerivWithinAt
    have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      (μ := (volume : Measure ℂ)) MeasurableSet.univ hT_deriv hT_inj
      (fun z => ENNReal.ofReal (f2 t a b z))
    rw [hT_img, Measure.restrict_univ] at hcov
    have hpt : ∀ w : ℂ,
        ENNReal.ofReal |((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ).det| *
          ENNReal.ofReal (f2 t a b (T w)) =
        ENNReal.ofReal ‖c‖ * ENNReal.ofReal (f2 t 0 1 w) := by
      intro w
      rw [det_complex_smul, abs_of_nonneg (sq_nonneg ‖c‖),
        ← ENNReal.ofReal_mul (sq_nonneg ‖c‖), ← ENNReal.ofReal_mul hc_norm.le]
      congr 1
      have h1 : T w - a = c * w := by dsimp [T]; ring
      have h2 : T w - b = c * (w - 1) := by dsimp [T, c]; ring
      have hdiv1 : (1 : ℂ) / (T w - a) = c⁻¹ * (1 / (w - 0)) := by
        rw [h1, sub_zero, one_div, mul_inv, one_div, mul_comm]
      have hdiv2 : (1 : ℂ) / (T w - b) = c⁻¹ * (1 / (w - 1)) := by
        rw [h2, one_div, mul_inv, one_div, mul_comm]
      unfold f2
      rw [hdiv1, hdiv2]
      have hcomb : c⁻¹ * (1 / (w - 0)) + (t : ℂ) * (c⁻¹ * (1 / (w - 1))) =
          c⁻¹ * (1 / (w - 0) + (t : ℂ) * (1 / (w - 1))) := by ring
      rw [hcomb, norm_mul, norm_mul, norm_mul, norm_inv]
      have hnorm0 : ‖c‖ ≠ 0 := hc_norm.ne'
      field_simp
    unfold E2
    rw [hcov]
    simp_rw [hpt]
    rw [MeasureTheory.lintegral_const_mul _ ((measurable_f2 t 0 1).ennreal_ofReal)]
    ring
end AffineInvariance
section EllipticPullback
private noncomputable def Phi (w : ℂ) : ℂ := (1 + Complex.cosh w) / 2
private def strip : Set ℂ := {w : ℂ | 0 < w.re ∧ 0 < w.im ∧ w.im < 2 * Real.pi}
private lemma measurableSet_strip : MeasurableSet strip := by
  have h1 : MeasurableSet {w : ℂ | (0 : ℝ) < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re |>.measurableSet
  have h2 : MeasurableSet {w : ℂ | (0 : ℝ) < w.im} :=
    isOpen_lt continuous_const Complex.continuous_im |>.measurableSet
  have h3 : MeasurableSet {w : ℂ | w.im < 2 * Real.pi} :=
    isOpen_lt Complex.continuous_im continuous_const |>.measurableSet
  exact h1.inter (h2.inter h3)
private lemma injOn_Phi_strip : Set.InjOn Phi strip := by
  intro w₁ hw₁ w₂ hw₂ heq
  have hcosh : Complex.cosh w₁ = Complex.cosh w₂ := by
    unfold Phi at heq
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have := congrArg (fun z : ℂ => 2 * z - 1) heq
    simpa [mul_div_cancel₀ _ h2] using this
  have hexp_eq : Complex.exp w₁ + Complex.exp (-w₁) = Complex.exp w₂ + Complex.exp (-w₂) := by
    unfold Complex.cosh at hcosh
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have := congrArg (fun z : ℂ => 2 * z) hcosh
    simpa [mul_div_cancel₀ _ h2] using this
  have hfac : (Complex.exp w₁ - Complex.exp w₂) *
      (1 - Complex.exp (-(w₁ + w₂))) = 0 := by
    have ha : Complex.exp (-(w₁ + w₂)) = Complex.exp (-w₁) * Complex.exp (-w₂) := by
      rw [neg_add, Complex.exp_add]
    rw [ha]
    have h1 : Complex.exp w₁ * Complex.exp (-w₁) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have h2 : Complex.exp w₂ * Complex.exp (-w₂) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    linear_combination hexp_eq - Complex.exp (-w₂) * h1 + Complex.exp (-w₁) * h2
  have hne : 1 - Complex.exp (-(w₁ + w₂)) ≠ 0 := by
    intro h0
    have he1 : Complex.exp (-(w₁ + w₂)) = 1 := (sub_eq_zero.mp h0).symm
    have hnorm := congrArg norm he1
    rw [Complex.norm_exp, norm_one] at hnorm
    have hneg : (-(w₁ + w₂)).re < 0 := by
      simp only [Complex.neg_re, Complex.add_re]
      linarith [hw₁.1, hw₂.1]
    have hlt : Real.exp (-(w₁ + w₂)).re < 1 := Real.exp_lt_one_iff.mpr hneg
    linarith
  have he : Complex.exp w₁ = Complex.exp w₂ :=
    sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hne)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have him : w₁.im = w₂.im + (n : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa [Complex.add_im, Complex.mul_im, Complex.I_im, Complex.I_re] using this
  have hpi : 0 < 2 * Real.pi := by positivity
  have hn_lt : (n : ℝ) < 1 := by nlinarith [hw₁.2.1, hw₁.2.2, hw₂.2.1, hw₂.2.2]
  have hn_gt : (-1 : ℝ) < (n : ℝ) := by nlinarith [hw₁.2.1, hw₁.2.2, hw₂.2.1, hw₂.2.2]
  have hn0 : n = 0 := by
    have h1 : n < 1 := by exact_mod_cast hn_lt
    have h2 : -1 < n := by exact_mod_cast hn_gt
    omega
  simpa [hn0] using hn
private lemma cosh_re_im (u v : ℝ) :
    (Complex.cosh ((u : ℂ) + (v : ℂ) * Complex.I)).re = Real.cosh u * Real.cos v ∧
    (Complex.cosh ((u : ℂ) + (v : ℂ) * Complex.I)).im = Real.sinh u * Real.sin v := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  constructor <;>
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.cosh_ofReal_re, Complex.cosh_ofReal_im, Complex.sinh_ofReal_re,
      Complex.sinh_ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im]
private lemma sinh_re_im (u v : ℝ) :
    (Complex.sinh ((u : ℂ) + (v : ℂ) * Complex.I)).re = Real.sinh u * Real.cos v ∧
    (Complex.sinh ((u : ℂ) + (v : ℂ) * Complex.I)).im = Real.cosh u * Real.sin v := by
  rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  constructor <;>
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.cosh_ofReal_re, Complex.cosh_ofReal_im, Complex.sinh_ofReal_re,
      Complex.sinh_ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im]
private lemma elliptic_identities {u v : ℝ} (hu : 0 < u) :
    let w : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    ‖Phi w‖ = (Real.cosh u + Real.cos v) / 2 ∧
    ‖Phi w - 1‖ = (Real.cosh u - Real.cos v) / 2 ∧
    ‖Complex.sinh w / 2‖ ^ 2 = ‖Phi w‖ * ‖Phi w - 1‖ ∧
    Phi w ≠ 0 ∧ Phi w - 1 ≠ 0 := by
  intro w
  obtain ⟨hcre, hcim⟩ := cosh_re_im u v
  obtain ⟨hsre, hsim⟩ := sinh_re_im u v
  have hcs : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
  have hsc : Real.sin v ^ 2 + Real.cos v ^ 2 = 1 := Real.sin_sq_add_cos_sq v
  have hcosh_gt : 1 < Real.cosh u := by
    have h1 := Real.one_le_cosh u
    have hsh : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
    nlinarith [hcs, hsh]
  have hcos_bounds : -1 ≤ Real.cos v ∧ Real.cos v ≤ 1 := abs_le.mp (Real.abs_cos_le_one v)
  have hpos1 : 0 < (Real.cosh u + Real.cos v) / 2 := by linarith
  have hpos2 : 0 < (Real.cosh u - Real.cos v) / 2 := by linarith
  have hPre : (Phi w).re = (1 + Real.cosh u * Real.cos v) / 2 := by
    dsimp only [w, Phi]
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.one_re, hcre]
  have hPim : (Phi w).im = (Real.sinh u * Real.sin v) / 2 := by
    dsimp only [w, Phi]
    simp only [Complex.div_ofNat_im, Complex.add_im, Complex.one_im, zero_add, hcim]
  have hn1_sq : ‖Phi w‖ ^ 2 = ((Real.cosh u + Real.cos v) / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hPre, hPim]
    linear_combination (-Real.sin v ^ 2 / 4) * hcs + ((Real.cosh u ^ 2 - 1) / 4) * hsc
  have hn2_sq : ‖Phi w - 1‖ ^ 2 = ((Real.cosh u - Real.cos v) / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hPre, hPim]
    linear_combination (-Real.sin v ^ 2 / 4) * hcs + ((Real.cosh u ^ 2 - 1) / 4) * hsc
  have hn1 : ‖Phi w‖ = (Real.cosh u + Real.cos v) / 2 := by
    nlinarith [norm_nonneg (Phi w), hpos1, hn1_sq]
  have hn2 : ‖Phi w - 1‖ = (Real.cosh u - Real.cos v) / 2 := by
    nlinarith [norm_nonneg (Phi w - 1), hpos2, hn2_sq]
  have hdet : ‖Complex.sinh w / 2‖ ^ 2 = ‖Phi w‖ * ‖Phi w - 1‖ := by
    rw [hn1, hn2, Complex.sq_norm, Complex.normSq_apply]
    dsimp only [w]
    simp only [Complex.div_ofNat_re, Complex.div_ofNat_im, hsre, hsim]
    linear_combination (-Real.cos v ^ 2 / 4) * hcs + (Real.cosh u ^ 2 / 4) * hsc
  have hne1 : Phi w ≠ 0 := norm_pos_iff.mp (by rw [hn1]; exact hpos1)
  have hne2 : Phi w - 1 ≠ 0 := norm_pos_iff.mp (by rw [hn2]; exact hpos2)
  exact ⟨hn1, hn2, hdet, hne1, hne2⟩
private lemma elliptic_sq_diff (t u v : ℝ) :
    let w : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    (((1 + t) * Real.cosh u + (t - 1) * Real.cos v) / 2) ^ 2 -
      ‖(Phi w - 1) + (t : ℂ) * Phi w‖ ^ 2 = t * Real.sin v ^ 2 := by
  intro w
  obtain ⟨hcre, hcim⟩ := cosh_re_im u v
  have hcs : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
  have hsc : Real.sin v ^ 2 + Real.cos v ^ 2 = 1 := Real.sin_sq_add_cos_sq v
  have hre : ((Phi w - 1) + (t : ℂ) * Phi w).re =
      ((1 + t) * Real.cosh u * Real.cos v + (t - 1)) / 2 := by
    dsimp only [w, Phi]
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im, hcre]
    ring
  have him : ((Phi w - 1) + (t : ℂ) * Phi w).im = ((1 + t) * Real.sinh u * Real.sin v) / 2 := by
    dsimp only [w, Phi]
    simp only [Complex.add_im, Complex.sub_im, Complex.one_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im, hcim]
    ring
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  have haux : ((1 + t) * Real.cosh u * Real.cos v + (t - 1)) ^ 2 +
      ((1 + t) * Real.sinh u * Real.sin v) ^ 2 =
      ((1 + t) * Real.cosh u + (t - 1) * Real.cos v) ^ 2 - 4 * t * Real.sin v ^ 2 := by
    linear_combination -((1 + t) ^ 2 * Real.sin v ^ 2) * hcs +
      ((1 + t) ^ 2 * Real.cosh u ^ 2 - (t - 1) ^ 2) * hsc
  linarith
private noncomputable def gEll (t u v : ℝ) : ℝ :=
  ((1 + t) * Real.cosh u + (t - 1) * Real.cos v) / 2 -
    ‖(Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1) + (t : ℂ) * Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖
private lemma E2_ge_elliptic {t : ℝ} (_ht : 0 ≤ t) :
    (ENNReal.ofReal Real.pi)⁻¹ *
      ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (gEll t u v) ≤ E2 t 0 1 := by
  have hderiv : ∀ w ∈ strip,
      HasFDerivWithinAt Phi
        (((Complex.sinh w / 2) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) strip w := by
    intro w _
    have hd : HasDerivAt Phi (Complex.sinh w / 2) w := by
      unfold Phi
      simpa using ((Complex.hasDerivAt_cosh w).const_add (1 : ℂ)).div_const (2 : ℂ)
    exact (hasFDerivAt_of_hasDerivAt_complex hd).hasFDerivWithinAt
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure ℂ)) measurableSet_strip hderiv injOn_Phi_strip
    (fun z => ENNReal.ofReal (f2 t 0 1 z))
  have hle : ∫⁻ w in strip,
      ENNReal.ofReal |(((Complex.sinh w / 2) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ :
        ℂ →L[ℝ] ℂ).det| * ENNReal.ofReal (f2 t 0 1 (Phi w)) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal (f2 t 0 1 z) := by
    rw [← hcov]
    exact MeasureTheory.setLIntegral_le_lintegral _ _
  have hval : ∀ w ∈ strip,
      ENNReal.ofReal |(((Complex.sinh w / 2) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ :
        ℂ →L[ℝ] ℂ).det| * ENNReal.ofReal (f2 t 0 1 (Phi w)) =
      ENNReal.ofReal (gEll t w.re w.im) := by
    intro w hw
    have hw_eq : (w.re : ℂ) + (w.im : ℂ) * Complex.I = w := Complex.re_add_im w
    obtain ⟨hn1, hn2, hdet, hne1, hne2⟩ := elliptic_identities (u := w.re) (v := w.im) hw.1
    rw [hw_eq] at hn1 hn2 hdet hne1 hne2
    rw [det_complex_smul, abs_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    rw [hdet]
    unfold f2 gEll
    rw [hw_eq, sub_zero]
    have hcomb : (1 : ℂ) / Phi w + (t : ℂ) * (1 / (Phi w - 1)) =
        ((Phi w - 1) + (t : ℂ) * Phi w) / (Phi w * (Phi w - 1)) := by
      field_simp [hne1, hne2]
    rw [hcomb]
    simp only [norm_div, norm_mul, norm_one]
    have hn1_pos : ‖Phi w‖ ≠ 0 := norm_ne_zero_iff.mpr hne1
    have hn2_pos : ‖Phi w - 1‖ ≠ 0 := norm_ne_zero_iff.mpr hne2
    have hring : ‖Phi w‖ * ‖Phi w - 1‖ *
        (1 / ‖Phi w‖ + t * (1 / ‖Phi w - 1‖) -
          ‖Phi w - 1 + (t : ℂ) * Phi w‖ / (‖Phi w‖ * ‖Phi w - 1‖)) =
        ‖Phi w - 1‖ + t * ‖Phi w‖ - ‖Phi w - 1 + (t : ℂ) * Phi w‖ := by
      field_simp [hn1_pos, hn2_pos]
    rw [hring, hn1, hn2]
    ring
  have hstrip_eq : ∫⁻ w in strip, ENNReal.ofReal (gEll t w.re w.im) =
      ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (gEll t u v) := by
    have mp := Complex.volume_preserving_equiv_real_prod
    have hmeq : ∀ w : ℂ, Complex.measurableEquivRealProd w = (w.re, w.im) := fun _ => rfl
    have hpre : Complex.measurableEquivRealProd ⁻¹'
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) = strip := by
      ext w
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo, hmeq]
      rfl
    have h1 : ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (gEll t p.1 p.2) =
        ∫⁻ w in strip, ENNReal.ofReal (gEll t w.re w.im) := by
      rw [← hpre]
      exact (mp.setLIntegral_comp_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding
        (fun p : ℝ × ℝ => ENNReal.ofReal (gEll t p.1 p.2))
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi))).symm
    rw [← h1]
    have hmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (gEll t p.1 p.2)) := by
      unfold gEll Phi
      fun_prop
    exact MeasureTheory.setLIntegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal (gEll t p.1 p.2))
      hmeas.aemeasurable
  unfold E2
  gcongr
  calc ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (gEll t u v)
      = ∫⁻ w in strip, ENNReal.ofReal (gEll t w.re w.im) := hstrip_eq.symm
    _ = ∫⁻ w in strip,
          ENNReal.ofReal |(((Complex.sinh w / 2) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ :
            ℂ →L[ℝ] ℂ).det| * ENNReal.ofReal (f2 t 0 1 (Phi w)) :=
        MeasureTheory.setLIntegral_congr_fun measurableSet_strip (fun w hw => (hval w hw).symm)
    _ ≤ ∫⁻ z : ℂ, ENNReal.ofReal (f2 t 0 1 z) := hle
end EllipticPullback
section PartTwoLowerBound
private def cQ : ℕ → ℚ
  | 0 => 1 / 2
  | k + 1 => cQ k * (2 * k + 1) / (2 * k + 4)
private def wQ : ℕ → ℚ
  | 0 => 1 / 2
  | k + 1 => wQ k * (2 * k + 3) / (2 * k + 4)
private def vQ : ℕ → ℚ
  | 0 => 1
  | k + 1 => vQ k * (2 * k + 1) / (2 * k + 2)
private lemma cQ_nonneg (k : ℕ) : 0 ≤ cQ k := by
  induction k with
  | zero => norm_num [cQ]
  | succ k ih =>
    unfold cQ
    exact div_nonneg (mul_nonneg ih (by positivity)) (by positivity)
private lemma wQ_nonneg (k : ℕ) : 0 ≤ wQ k := by
  induction k with
  | zero => norm_num [wQ]
  | succ k ih =>
    unfold wQ
    exact div_nonneg (mul_nonneg ih (by positivity)) (by positivity)
private lemma vQ_nonneg (k : ℕ) : 0 ≤ vQ k := by
  induction k with
  | zero => norm_num [vQ]
  | succ k ih =>
    unfold vQ
    exact div_nonneg (mul_nonneg ih (by positivity)) (by positivity)
private lemma cQ_eq_catalan (k : ℕ) : cQ k = (catalan k : ℚ) / (2 * 4 ^ k) := by
  induction k with
  | zero => simp [cQ]
  | succ k ih =>
    rw [cQ, ih]
    have hcb : ((k + 1 : ℕ) : ℚ) * ((k + 1).centralBinom : ℚ) =
        2 * (2 * (k : ℚ) + 1) * (k.centralBinom : ℚ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    have hc1 : ((k + 1 : ℕ) : ℚ) * (catalan k : ℚ) = (k.centralBinom : ℚ) := by
      exact_mod_cast succ_mul_catalan_eq_centralBinom k
    have hc2 : ((k + 2 : ℕ) : ℚ) * (catalan (k + 1) : ℚ) = ((k + 1).centralBinom : ℚ) := by
      exact_mod_cast succ_mul_catalan_eq_centralBinom (k + 1)
    have hrec : ((k : ℚ) + 2) * (catalan (k + 1) : ℚ) = (4 * (k : ℚ) + 2) * (catalan k : ℚ) := by
      have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
      apply mul_left_cancel₀ hk1
      push_cast at hcb hc1 hc2
      linear_combination (k + 1 : ℚ) * hc2 + hcb - 2 * (2 * k + 1) * hc1
    have hd1 : (2 * (k : ℚ) + 4) ≠ 0 := by positivity
    have hd2 : (4 : ℚ) ^ k ≠ 0 := by positivity
    rw [pow_succ]
    field_simp [hd1, hd2]
    linear_combination -2 * hrec
private lemma cQ_conv (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), cQ i * cQ (n - i) = 2 * cQ (n + 1) := by
  have h1 : ∀ i ∈ Finset.range (n + 1),
      cQ i * cQ (n - i) = ((catalan i * catalan (n - i) : ℕ) : ℚ) / (4 * 4 ^ n) := by
    intro i hi
    have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [cQ_eq_catalan, cQ_eq_catalan, Nat.cast_mul, div_mul_div_comm]
    congr 1
    calc (2 * (4 : ℚ) ^ i) * (2 * 4 ^ (n - i))
        = 4 * (4 ^ i * 4 ^ (n - i)) := by ring
      _ = 4 * 4 ^ (i + (n - i)) := by rw [← pow_add]
      _ = 4 * 4 ^ n := by rw [Nat.add_sub_of_le hle]
  have hcat : (∑ i ∈ Finset.range (n + 1), catalan i * catalan (n - i)) = catalan (n + 1) := by
    rw [catalan_succ, Finset.sum_range]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_div, ← Nat.cast_sum, hcat,
    cQ_eq_catalan, pow_succ]
  have hd : (4 : ℚ) ^ n ≠ 0 := by positivity
  field_simp [hd]
private lemma catalan_poly_le_one_sub_sqrt (N : ℕ) (hN : 1 ≤ N) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∑ k ∈ Finset.range N, (cQ k : ℝ) * x ^ (k + 1) ≤ 1 - Real.sqrt (1 - x) := by
  let P : ℝ → ℝ := fun y => ∑ k ∈ Finset.range N, (cQ k : ℝ) * y ^ (k + 1)
  have hsq_ge : ∀ y : ℝ, 0 ≤ y → 1 - y ≤ (1 - P y) ^ 2 := by
    intro y hy
    have hsq : (P y) ^ 2 =
        ∑ p ∈ Finset.range N ×ˢ Finset.range N,
          ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2) := by
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      apply Finset.sum_congr rfl
      intro p _
      rw [pow_add, pow_add]
      ring
    let lo := (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 + 1 < N)
    let hi := (Finset.range N ×ˢ Finset.range N).filter (fun p => ¬ (p.1 + p.2 + 1 < N))
    have hsplit : (P y) ^ 2 =
        (∑ p ∈ lo, ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) +
        (∑ p ∈ hi, ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) := by
      rw [hsq, Finset.sum_filter_add_sum_filter_not]
    have hhi_nn : 0 ≤ ∑ p ∈ hi, ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2) := by
      apply Finset.sum_nonneg
      intro p _
      have h1 : (0 : ℝ) ≤ (cQ p.1 : ℝ) := by exact_mod_cast cQ_nonneg p.1
      have h2 : (0 : ℝ) ≤ (cQ p.2 : ℝ) := by exact_mod_cast cQ_nonneg p.2
      positivity
    have hlo_eq : (∑ p ∈ lo, ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) =
        2 * P y - y := by
      have hfiber : (∑ p ∈ lo, ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) =
          ∑ n ∈ Finset.range (N - 1),
            ∑ p ∈ lo.filter (fun p => p.1 + p.2 = n),
              ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2)]
        intro p hp
        simp only [lo, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
        omega
      rw [hfiber]
      have hterm : ∀ n ∈ Finset.range (N - 1),
          (∑ p ∈ lo.filter (fun p => p.1 + p.2 = n),
            ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) =
          2 * (cQ (n + 1) : ℝ) * y ^ (n + 2) := by
        intro n hn
        have hnlt : n < N - 1 := Finset.mem_range.mp hn
        have hbij : (∑ p ∈ lo.filter (fun p => p.1 + p.2 = n),
            ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) =
            ∑ i ∈ Finset.range (n + 1), ((cQ i * cQ (n - i) : ℚ) : ℝ) * y ^ (n + 2) := by
          symm
          refine Finset.sum_bij (fun i _ => (i, n - i)) ?_ ?_ ?_ ?_
          · intro i hi
            have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            simp only [lo, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
          · intro i₁ _ i₂ _ h
            exact congrArg Prod.fst h
          · intro p hp
            simp only [lo, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
            refine ⟨p.1, Finset.mem_range.mpr (by omega), ?_⟩
            ext
            · rfl
            · dsimp only; omega
          · intro i hi
            have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [Nat.add_sub_of_le hi', Rat.cast_mul]
        rw [hbij, ← Finset.sum_mul, ← Rat.cast_sum, cQ_conv n]
        push_cast; ring
      rw [Finset.sum_congr rfl hterm]
      have hP_split : P y = (cQ 0 : ℝ) * y ^ 1 +
          ∑ n ∈ Finset.range (N - 1), (cQ (n + 1) : ℝ) * y ^ (n + 2) := by
        dsimp [P]
        conv_lhs => rw [show N = (N - 1) + 1 by omega]
        rw [Finset.sum_range_succ']
        rw [add_comm]
      have hc0 : (cQ 0 : ℝ) = 1 / 2 := by norm_num [cQ]
      rw [hP_split, hc0, mul_add, Finset.mul_sum]
      simp_rw [← mul_assoc]
      ring
    nlinarith [hsplit, hhi_nn, hlo_eq]
  have hP_le1 : ∀ y : ℝ, 0 ≤ y → y < 1 → P y ≤ 1 := by
    intro y hy0 hy1
    by_contra! hgt
    have hcont : ContinuousOn (fun s => 1 - P s) (Set.Icc 0 y) := by
      dsimp [P]
      fun_prop
    have hmem : (0 : ℝ) ∈ Set.Icc (1 - P y) (1 - P 0) := by
      have hP0 : P 0 = 0 := by
        dsimp [P]
        apply Finset.sum_eq_zero
        intro k _
        simp [zero_pow (Nat.succ_ne_zero k)]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hy0 hcont hmem
    dsimp only at hz0
    have hbad := hsq_ge z hz.1
    rw [hz0] at hbad
    linarith [hz.2]
  have hPx_le1 : P x ≤ 1 := by
    rcases eq_or_lt_of_le hx1 with rfl | hlt
    · have hcont : Continuous P := by dsimp [P]; fun_prop
      have htend : Filter.Tendsto (fun n : ℕ => P (1 - 1 / ((n : ℝ) + 2)))
          Filter.atTop (𝓝 (P 1)) := by
        have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2))
            Filter.atTop (𝓝 1) := by
          have ha : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
          simpa using tendsto_const_nhds.sub ha
        exact hcont.continuousAt.tendsto.comp h1
      exact le_of_tendsto htend (Filter.Eventually.of_forall fun n => by
        apply hP_le1
        · have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by
            rw [div_le_one this]; linarith
          linarith
        · have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          linarith)
    · exact hP_le1 x hx0 hlt
  have hrt : Real.sqrt (1 - x) ≤ 1 - P x := by
    rw [Real.sqrt_le_left (by linarith)]
    exact hsq_ge x hx0
  linarith
private lemma integral_sin_even (k : ℕ) :
    ∫ v in (0 : ℝ)..(2 * Real.pi), Real.sin v ^ (2 * (k + 1)) = 2 * Real.pi * (wQ k : ℝ) := by
  induction k with
  | zero =>
    have h := integral_sin_pow (a := (0 : ℝ)) (b := 2 * Real.pi) 0
    simp only [Nat.cast_zero, zero_add, pow_zero, intervalIntegral.integral_const, smul_eq_mul,
      mul_one, Real.sin_zero, Real.sin_two_pi, pow_one, zero_mul, sub_self, zero_div] at h
    norm_num [wQ]
    linarith
  | succ k ih =>
    have h := integral_sin_pow (a := (0 : ℝ)) (b := 2 * Real.pi) (2 * (k + 1))
    rw [show 2 * (k + 1) + 2 = 2 * (k + 1 + 1) by omega] at h
    rw [h, ih]
    simp only [Real.sin_zero, Real.sin_two_pi, zero_pow (Nat.succ_ne_zero _), zero_mul, sub_self,
      zero_div, zero_add, wQ, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat,
      Rat.cast_natCast]
    push_cast
    ring
private lemma integral_cos_even (k : ℕ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * k) = (Real.pi / 2) * (vQ k : ℝ) := by
  induction k with
  | zero =>
    simp [vQ]
  | succ k ih =>
    have h := integral_cos_pow (a := (0 : ℝ)) (b := Real.pi / 2) (2 * k)
    rw [show 2 * k + 2 = 2 * (k + 1) by omega] at h
    rw [h, ih]
    simp only [Real.cos_pi_div_two, Real.sin_zero, zero_pow (Nat.succ_ne_zero _), zero_mul,
      mul_zero, sub_self, zero_div, zero_add, vQ, Rat.cast_div, Rat.cast_mul, Rat.cast_add,
      Rat.cast_ofNat, Rat.cast_natCast]
    push_cast
    ring
private lemma lintegral_inv_cosh_odd_ge (k : ℕ) :
    ENNReal.ofReal ((Real.pi / 2) * (vQ k : ℝ)) ≤
      ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (((Real.cosh u) ^ (2 * k + 1))⁻¹) := by
  let f : ℝ → ℝ := fun θ => Real.arsinh (Real.tan θ)
  have hsub : f '' Set.Ioo (0 : ℝ) (Real.pi / 2) ⊆ Set.Ioi (0 : ℝ) := by
    rintro u ⟨θ, hθ, rfl⟩
    dsimp [f]
    have htan : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
    have hsh : Real.sinh 0 < Real.sinh (Real.arsinh (Real.tan θ)) := by
      rw [Real.sinh_zero, Real.sinh_arsinh]; exact htan
    exact Real.sinh_strictMono.lt_iff_lt.mp hsh
  have hinj : Set.InjOn f (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
    intro a ha b hb hab
    have htan : Real.tan a = Real.tan b := by
      have := congrArg Real.sinh hab
      simpa [f, Real.sinh_arsinh] using this
    exact Real.strictMonoOn_tan.injOn
      ⟨by linarith [Real.pi_pos, ha.1], ha.2⟩
      ⟨by linarith [Real.pi_pos, hb.1], hb.2⟩ htan
  have hcos_pos : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), 0 < Real.cos θ := fun θ hθ =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hrt_cos : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      Real.sqrt (1 + Real.tan θ ^ 2) = (Real.cos θ)⁻¹ := by
    intro θ hθ
    have hc := hcos_pos θ hθ
    rw [Real.tan_eq_sin_div_cos]
    have h1 : 1 + (Real.sin θ / Real.cos θ) ^ 2 = ((Real.cos θ)⁻¹) ^ 2 := by
      field_simp [hc.ne']
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [h1, Real.sqrt_sq (by positivity)]
  have hderiv : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt f (Real.cos θ)⁻¹ (Set.Ioo (0 : ℝ) (Real.pi / 2)) θ := by
    intro θ hθ
    have hc := hcos_pos θ hθ
    have h1 : HasDerivAt Real.tan (Real.cos θ ^ 2)⁻¹ θ := by
      simpa [one_div] using Real.hasDerivAt_tan hc.ne'
    have h2 : HasDerivAt Real.arsinh (Real.sqrt (1 + Real.tan θ ^ 2))⁻¹ (Real.tan θ) :=
      Real.hasDerivAt_arsinh (Real.tan θ)
    have h3 := h2.comp θ h1
    rw [hrt_cos θ hθ, inv_inv] at h3
    have hsimp : Real.cos θ * (Real.cos θ ^ 2)⁻¹ = (Real.cos θ)⁻¹ := by
      field_simp [hc.ne']
    rw [hsimp] at h3
    exact h3.hasDerivWithinAt
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    measurableSet_Ioo hderiv hinj
    (fun u => ENNReal.ofReal (((Real.cosh u) ^ (2 * k + 1))⁻¹))
  have hpt : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      ENNReal.ofReal |(Real.cos θ)⁻¹| * ENNReal.ofReal (((Real.cosh (f θ)) ^ (2 * k + 1))⁻¹) =
        ENNReal.ofReal (Real.cos θ ^ (2 * k)) := by
    intro θ hθ
    have hc := hcos_pos θ hθ
    rw [abs_of_pos (inv_pos.mpr hc), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [f]
    rw [Real.cosh_arsinh, hrt_cos θ hθ, inv_pow, inv_inv, pow_succ]
    field_simp [hc.ne']
  have hint_oo : IntegrableOn (fun θ => Real.cos θ ^ (2 * k)) (Set.Ioo 0 (Real.pi / 2)) volume :=
    ((by fun_prop : Continuous _).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hnn_oo : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (Real.pi / 2))]
      fun θ => Real.cos θ ^ (2 * k) :=
    Filter.Eventually.of_forall (fun θ => by
      dsimp only; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k)
  calc ENNReal.ofReal ((Real.pi / 2) * (vQ k : ℝ))
      = ENNReal.ofReal (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * k)) := by
        rw [integral_cos_even k]
    _ = ENNReal.ofReal (∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), Real.cos θ ^ (2 * k)) := by
        rw [intervalIntegral.integral_of_le (by positivity), MeasureTheory.integral_Ioc_eq_integral_Ioo]
    _ = ∫⁻ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), ENNReal.ofReal (Real.cos θ ^ (2 * k)) :=
        MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_oo hnn_oo
    _ = ∫⁻ θ in Set.Ioo (0 : ℝ) (Real.pi / 2),
          ENNReal.ofReal |(Real.cos θ)⁻¹| * ENNReal.ofReal (((Real.cosh (f θ)) ^ (2 * k + 1))⁻¹) :=
        MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo (fun θ hθ => (hpt θ hθ).symm)
    _ = ∫⁻ u in f '' Set.Ioo (0 : ℝ) (Real.pi / 2),
          ENNReal.ofReal (((Real.cosh u) ^ (2 * k + 1))⁻¹) := hcov.symm
    _ ≤ ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (((Real.cosh u) ^ (2 * k + 1))⁻¹) :=
        MeasureTheory.lintegral_mono_set hsub
def aNat : ℕ → ℕ
  | 0 => 250000000
  | k + 1 => (aNat k * (2 * k + 1) * (2 * k + 3) * (2 * k + 1)) /
      ((2 * k + 4) * (2 * k + 4) * (2 * k + 2))
def sumNat : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, a, acc =>
    let k := 38 - (n + 1)
    sumNat n ((a * (2 * k + 1) * (2 * k + 3) * (2 * k + 1)) /
      ((2 * k + 4) * (2 * k + 4) * (2 * k + 2))) (acc + a)
private lemma aNat_le_term (k : ℕ) :
    (aNat k : ℚ) / 1000000000 ≤ cQ k * wQ k * vQ k := by
  induction k with
  | zero => norm_num [aNat, cQ, wQ, vQ]
  | succ k ih =>
    have hdiv : ((aNat (k + 1) : ℕ) : ℚ) *
        (((2 * k + 4) * (2 * k + 4) * (2 * k + 2) : ℕ) : ℚ) ≤
        ((aNat k * (2 * k + 1) * (2 * k + 3) * (2 * k + 1) : ℕ) : ℚ) := by
      exact_mod_cast Nat.div_mul_le_self (aNat k * (2 * k + 1) * (2 * k + 3) * (2 * k + 1))
        ((2 * k + 4) * (2 * k + 4) * (2 * k + 2))
    have hden_pos : (0 : ℚ) < ((2 * k + 4) * (2 * k + 4) * (2 * k + 2) : ℕ) := by positivity
    have hstep : (aNat (k + 1) : ℚ) / 1000000000 ≤
        ((aNat k : ℚ) / 1000000000) *
          (((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
            ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2))) := by
      push_cast at hdiv hden_pos
      have h1 : (aNat (k + 1) : ℚ) ≤
          ((aNat k : ℚ) * (2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
            ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2)) :=
        (le_div_iff₀ hden_pos).mpr hdiv
      have h2 := div_le_div_of_nonneg_right h1 (by norm_num : (0 : ℚ) ≤ 1000000000)
      linarith [show ((aNat k : ℚ) * (2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
            ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2)) / 1000000000 =
          ((aNat k : ℚ) / 1000000000) *
            (((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
              ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2))) by ring]
    have hfac_nn : (0 : ℚ) ≤
        ((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
          ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2)) := by positivity
    have hmul := mul_le_mul_of_nonneg_right ih hfac_nn
    have hrhs : cQ (k + 1) * wQ (k + 1) * vQ (k + 1) =
        (cQ k * wQ k * vQ k) *
          (((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
            ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2))) := by
      rw [cQ, wQ, vQ]
      have hd1 : (2 * (k : ℚ) + 4) ≠ 0 := by positivity
      have hd2 : (2 * (k : ℚ) + 2) ≠ 0 := by positivity
      field_simp [hd1, hd2]
    linarith
private lemma sumNat_eq (n : ℕ) (hn : n ≤ 38) (acc : ℕ) :
    sumNat n (aNat (38 - n)) acc = acc + ∑ j ∈ Finset.range n, aNat (38 - n + j) := by
  induction n generalizing acc with
  | zero => simp [sumNat]
  | succ n ih =>
    have hn' : n ≤ 38 := by omega
    have hk : 38 - (n + 1) + 1 = 38 - n := by omega
    unfold sumNat
    dsimp only
    have ha : (aNat (38 - (n + 1)) * (2 * (38 - (n + 1)) + 1) * (2 * (38 - (n + 1)) + 3) *
        (2 * (38 - (n + 1)) + 1)) /
        ((2 * (38 - (n + 1)) + 4) * (2 * (38 - (n + 1)) + 4) * (2 * (38 - (n + 1)) + 2)) =
        aNat (38 - n) := by
      rw [← hk, aNat]
    rw [ha, ih hn', Finset.sum_range_succ']
    have hidx : ∀ j : ℕ, 38 - n + j = 38 - (n + 1) + (j + 1) := fun j => by omega
    simp_rw [hidx, Nat.add_zero]
    omega
private lemma nat_sum38_ge : 91300000000000 ≤ 314159 * sumNat 38 250000000 0 := by decide
private lemma rational_sum38_ge :
    (913 / 1000 : ℚ) ≤ (314159 / 100000 : ℚ) * ∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k := by
  have heq : ∑ k ∈ Finset.range 38, aNat k = sumNat 38 250000000 0 := by
    have h := sumNat_eq 38 le_rfl 0
    simpa [aNat] using h.symm
  have hle : ((∑ k ∈ Finset.range 38, aNat k : ℕ) : ℚ) / 1000000000 ≤
      ∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k := by
    rw [Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum (fun k _ => aNat_le_term k)
  have hnat : (91300000000000 : ℚ) ≤ 314159 * ((∑ k ∈ Finset.range 38, aNat k : ℕ) : ℚ) := by
    rw [heq]
    exact_mod_cast nat_sum38_ge
  linarith
private lemma elliptic_one_ge : ENNReal.ofReal (913 / 1000 : ℝ) ≤
    (ENNReal.ofReal Real.pi)⁻¹ *
      ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (gEll 1 u v) := by
  have hg1 : ∀ u v : ℝ, 0 < u →
      ∑ k ∈ Finset.range 38,
        (cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) * ((Real.cosh u) ^ (2 * k + 1))⁻¹ ≤
        gEll 1 u v := by
    intro u v hu
    have hcosh_pos : 0 < Real.cosh u := Real.cosh_pos u
    have hcosh_ge1 : 1 ≤ Real.cosh u := Real.one_le_cosh u
    have hR_sq : ‖Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1 +
        Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 =
        Real.cosh u ^ 2 - Real.sin v ^ 2 := by
      have hd := elliptic_sq_diff 1 u v
      norm_num at hd
      linarith
    have hR : ‖Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1 +
        Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖ =
        Real.sqrt (Real.cosh u ^ 2 - Real.sin v ^ 2) := by
      rw [← hR_sq, Real.sqrt_sq (norm_nonneg _)]
    have hg_eq : gEll 1 u v = Real.cosh u * (1 - Real.sqrt (1 - Real.sin v ^ 2 / Real.cosh u ^ 2)) := by
      unfold gEll
      norm_num
      rw [hR]
      have hfactor : Real.cosh u ^ 2 - Real.sin v ^ 2 =
          Real.cosh u ^ 2 * (1 - Real.sin v ^ 2 / Real.cosh u ^ 2) := by
        field_simp [hcosh_pos.ne']
      rw [hfactor, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcosh_pos.le]
      ring
    rw [hg_eq]
    have hx0 : 0 ≤ Real.sin v ^ 2 / Real.cosh u ^ 2 := by positivity
    have hx1 : Real.sin v ^ 2 / Real.cosh u ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hs : Real.sin v ^ 2 ≤ 1 := Real.sin_sq_le_one v
      nlinarith [hcosh_ge1, hs]
    have hpoly := catalan_poly_le_one_sub_sqrt 38 (by omega)
      (Real.sin v ^ 2 / Real.cosh u ^ 2) hx0 hx1
    have hmul := mul_le_mul_of_nonneg_left hpoly hcosh_pos.le
    rw [Finset.mul_sum] at hmul
    refine le_trans ?_ hmul
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro k _
    rw [div_pow, ← pow_mul, ← pow_mul]
    have hpow : Real.cosh u * (Real.cosh u ^ (2 * (k + 1)))⁻¹ =
        (Real.cosh u ^ (2 * k + 1))⁻¹ := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ, mul_inv]
      field_simp [hcosh_pos.ne']
    have hring : (cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) * (Real.cosh u ^ (2 * k + 1))⁻¹ =
        Real.cosh u * ((cQ k : ℝ) * (Real.sin v ^ (2 * (k + 1)) / Real.cosh u ^ (2 * (k + 1)))) := by
      rw [div_eq_mul_inv]
      linear_combination (cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) * hpow.symm
    exact hring
  have hterm_int : ∀ k : ℕ,
      ENNReal.ofReal (Real.pi ^ 2 * (cQ k * wQ k * vQ k : ℚ)) ≤
        ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal ((cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) * ((Real.cosh u) ^ (2 * k + 1))⁻¹) := by
    intro k
    have hc_nn : (0 : ℝ) ≤ (cQ k : ℝ) := by exact_mod_cast cQ_nonneg k
    have hpt : ∀ u v : ℝ,
        ENNReal.ofReal ((cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) * ((Real.cosh u) ^ (2 * k + 1))⁻¹) =
        ENNReal.ofReal (cQ k : ℝ) * ENNReal.ofReal (((Real.cosh u) ^ (2 * k + 1))⁻¹) *
          ENNReal.ofReal (Real.sin v ^ (2 * (k + 1))) := by
      intro u v
      have hs_nn : 0 ≤ Real.sin v ^ (2 * (k + 1)) := by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
      have hc_pos : 0 ≤ ((Real.cosh u) ^ (2 * k + 1))⁻¹ := by positivity
      rw [← ENNReal.ofReal_mul hc_nn, ← ENNReal.ofReal_mul (mul_nonneg hc_nn hc_pos)]
      congr 1; ring
    simp_rw [hpt]
    have hsin_eq : ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (Real.sin v ^ (2 * (k + 1))) =
        ENNReal.ofReal (2 * Real.pi * (wQ k : ℝ)) := by
      have hint : IntegrableOn (fun v => Real.sin v ^ (2 * (k + 1)))
          (Set.Ioo 0 (2 * Real.pi)) volume :=
        ((by fun_prop : Continuous _).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))]
          fun v => Real.sin v ^ (2 * (k + 1)) :=
        Filter.Eventually.of_forall fun v => by dsimp only; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by positivity), integral_sin_even k]
    have hpull : ∀ u : ℝ,
        ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (cQ k : ℝ) * ENNReal.ofReal (((Real.cosh u) ^ (2 * k + 1))⁻¹) *
            ENNReal.ofReal (Real.sin v ^ (2 * (k + 1))) =
        (ENNReal.ofReal (cQ k : ℝ) * ENNReal.ofReal (2 * Real.pi * (wQ k : ℝ))) *
          ENNReal.ofReal (((Real.cosh u) ^ (2 * k + 1))⁻¹) := by
      intro u
      rw [MeasureTheory.lintegral_const_mul _ (by fun_prop), hsin_eq]
      ring
    simp_rw [hpull]
    rw [MeasureTheory.lintegral_const_mul _ (by fun_prop)]
    have hw_nn : (0 : ℝ) ≤ (wQ k : ℝ) := by exact_mod_cast wQ_nonneg k
    have hv_nn : (0 : ℝ) ≤ (vQ k : ℝ) := by exact_mod_cast vQ_nonneg k
    have hprod_eq : ENNReal.ofReal (Real.pi ^ 2 * (cQ k * wQ k * vQ k : ℚ)) =
        (ENNReal.ofReal (cQ k : ℝ) * ENNReal.ofReal (2 * Real.pi * (wQ k : ℝ))) *
          ENNReal.ofReal ((Real.pi / 2) * (vQ k : ℝ)) := by
      rw [← ENNReal.ofReal_mul hc_nn,
        ← ENNReal.ofReal_mul (mul_nonneg hc_nn (by positivity))]
      congr 1
      push_cast
      ring
    rw [hprod_eq]
    gcongr
    exact lintegral_inv_cosh_odd_ge k
  have hsum_le : ENNReal.ofReal (Real.pi ^ 2 * (∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ)) ≤
      ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (gEll 1 u v) := by
    have hcast : ENNReal.ofReal (Real.pi ^ 2 * (∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ)) =
        ∑ k ∈ Finset.range 38, ENNReal.ofReal (Real.pi ^ 2 * (cQ k * wQ k * vQ k : ℚ)) := by
      rw [Rat.cast_sum, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
      intro k _
      have hqnn : 0 ≤ cQ k * wQ k * vQ k :=
        mul_nonneg (mul_nonneg (cQ_nonneg k) (wQ_nonneg k)) (vQ_nonneg k)
      have hR : (0 : ℝ) ≤ (cQ k * wQ k * vQ k : ℚ) := by exact_mod_cast hqnn
      positivity
    rw [hcast]
    calc ∑ k ∈ Finset.range 38, ENNReal.ofReal (Real.pi ^ 2 * (cQ k * wQ k * vQ k : ℚ))
        ≤ ∑ k ∈ Finset.range 38,
            ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
              ENNReal.ofReal ((cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) *
                ((Real.cosh u) ^ (2 * k + 1))⁻¹) :=
          Finset.sum_le_sum (fun k _ => hterm_int k)
      _ = ∫⁻ u in Set.Ioi (0 : ℝ), ∑ k ∈ Finset.range 38,
            ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
              ENNReal.ofReal ((cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) *
                ((Real.cosh u) ^ (2 * k + 1))⁻¹) := by
          rw [MeasureTheory.lintegral_finsetSum]
          intro k _
          have hm : Measurable (fun p : ℝ × ℝ =>
              ENNReal.ofReal ((cQ k : ℝ) * Real.sin p.2 ^ (2 * (k + 1)) *
                ((Real.cosh p.1) ^ (2 * k + 1))⁻¹)) := by fun_prop
          exact hm.lintegral_prod_right'
      _ = ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ∑ k ∈ Finset.range 38,
              ENNReal.ofReal ((cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) *
                ((Real.cosh u) ^ (2 * k + 1))⁻¹) := by
          refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
          rw [MeasureTheory.lintegral_finsetSum]
          intro k _; fun_prop
      _ = ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (∑ k ∈ Finset.range 38,
              (cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) * ((Real.cosh u) ^ (2 * k + 1))⁻¹) := by
          refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
          refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo (fun v _ => ?_)
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro k _
          have h1 : (0 : ℝ) ≤ (cQ k : ℝ) := by exact_mod_cast cQ_nonneg k
          have h2 : 0 ≤ Real.sin v ^ (2 * (k + 1)) := by
            rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
          have h3 : 0 ≤ ((Real.cosh u) ^ (2 * k + 1))⁻¹ := by positivity
          positivity
      _ ≤ ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (gEll 1 u v) := by
          refine MeasureTheory.setLIntegral_mono' measurableSet_Ioi (fun u hu => ?_)
          exact MeasureTheory.setLIntegral_mono' measurableSet_Ioo
            (fun v _ => ENNReal.ofReal_le_ofReal (hg1 u v hu))
  have hpi_bound : (913 / 1000 : ℝ) ≤ Real.pi * (∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ) := by
    have hq : (913 / 1000 : ℝ) ≤ (314159 / 100000 : ℝ) *
        ((∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ) : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr rational_sum38_ge
      simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using h
    have hpi : (314159 / 100000 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d6]
    have hsum_nn : (0 : ℝ) ≤ ((∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ) : ℝ) := by
      have : 0 ≤ (314159 / 100000 : ℝ) * ((∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ) : ℝ) := by
        linarith
      nlinarith
    exact hq.trans (mul_le_mul_of_nonneg_right hpi hsum_nn)
  have hdiv_pi : ENNReal.ofReal (Real.pi * (∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ)) =
      (ENNReal.ofReal Real.pi)⁻¹ *
        ENNReal.ofReal (Real.pi ^ 2 * (∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ)) := by
    rw [← ENNReal.ofReal_inv_of_pos Real.pi_pos, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [Real.pi_pos.ne']
  calc ENNReal.ofReal (913 / 1000 : ℝ)
      ≤ ENNReal.ofReal (Real.pi * (∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ)) :=
        ENNReal.ofReal_le_ofReal hpi_bound
    _ = (ENNReal.ofReal Real.pi)⁻¹ *
          ENNReal.ofReal (Real.pi ^ 2 * (∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ)) :=
        hdiv_pi
    _ ≤ (ENNReal.ofReal Real.pi)⁻¹ *
          ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (gEll 1 u v) := by gcongr
end PartTwoLowerBound
end Erdos114H2Proof
namespace Erdos114H3A
open MeasureTheory Set
open scoped ENNReal
lemma poisson_integral {r : ℝ} (hr : |r| < 1) :
    ∫ v in (0 : ℝ)..Real.pi, (1 - r ^ 2) / (1 + 2 * r * Real.cos v + r ^ 2) = Real.pi := by
  have hden1 : ∀ v : ℝ, 0 < 1 + r * Real.cos v := by
    intro v
    have h1 : |r * Real.cos v| ≤ |r| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_cos_le_one v)
    have h2 : -|r| ≤ r * Real.cos v := (abs_le.mp h1).1
    linarith
  have hden2 : ∀ v : ℝ, 0 < 1 + 2 * r * Real.cos v + r ^ 2 := by
    intro v
    have h1 : 1 + 2 * r * Real.cos v + r ^ 2 = (1 + r * Real.cos v) ^ 2 + (r * Real.sin v) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq v]
    rw [h1]
    have hp := hden1 v
    positivity
  let F : ℝ → ℝ := fun v => v - 2 * Real.arctan (r * Real.sin v / (1 + r * Real.cos v))
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt F ((1 - r ^ 2) / (1 + 2 * r * Real.cos v + r ^ 2)) v := by
    intro v _
    have hd1 : 1 + r * Real.cos v ≠ 0 := (hden1 v).ne'
    have hd2 : 1 + 2 * r * Real.cos v + r ^ 2 ≠ 0 := (hden2 v).ne'
    have hnum : HasDerivAt (fun x => r * Real.sin x) (r * Real.cos v) v :=
      (Real.hasDerivAt_sin v).const_mul r
    have hden : HasDerivAt (fun x => 1 + r * Real.cos x) (-(r * Real.sin v)) v := by
      simpa [mul_neg] using ((Real.hasDerivAt_cos v).const_mul r).const_add 1
    have hq := hnum.div hden hd1
    have hq_val : (r * Real.cos v * (1 + r * Real.cos v) - r * Real.sin v * -(r * Real.sin v)) /
        (1 + r * Real.cos v) ^ 2 = (r * Real.cos v + r ^ 2) / (1 + r * Real.cos v) ^ 2 := by
      congr 1
      nlinarith [Real.sin_sq_add_cos_sq v]
    rw [hq_val] at hq
    have hatan := (Real.hasDerivAt_arctan (r * Real.sin v / (1 + r * Real.cos v))).comp v hq
    have hF := (hasDerivAt_id v).sub (hatan.const_mul 2)
    have hsimp : 1 - 2 * (1 / (1 + (r * Real.sin v / (1 + r * Real.cos v)) ^ 2) *
        ((r * Real.cos v + r ^ 2) / (1 + r * Real.cos v) ^ 2)) =
        (1 - r ^ 2) / (1 + 2 * r * Real.cos v + r ^ 2) := by
      have hsq : 1 + (r * Real.sin v / (1 + r * Real.cos v)) ^ 2 =
          (1 + 2 * r * Real.cos v + r ^ 2) / (1 + r * Real.cos v) ^ 2 := by
        field_simp [hd1]
        nlinarith [Real.sin_sq_add_cos_sq v]
      rw [hsq]
      field_simp [hd1, hd2]
      ring
    exact hF.congr_deriv hsimp
  have hint : IntervalIntegrable (fun v => (1 - r ^ 2) / (1 + 2 * r * Real.cos v + r ^ 2))
      volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    exact continuous_const.div (by fun_prop) (fun v => (hden2 v).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F]
lemma sin_sq_div_poisson {r : ℝ} (hr : |r| < 1) :
    ∫ v in (0 : ℝ)..Real.pi, Real.sin v ^ 2 / (1 + 2 * r * Real.cos v + r ^ 2) = Real.pi / 2 := by
  by_cases hr0 : r = 0
  · subst hr0
    simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, div_one]
    have h := integral_sin_pow (a := (0 : ℝ)) (b := Real.pi) 0
    simp only [Nat.cast_zero, zero_add, pow_zero, intervalIntegral.integral_const, smul_eq_mul,
      mul_one, Real.sin_zero, Real.sin_pi, pow_one, zero_mul, sub_self, zero_div] at h
    linarith
  · have hden2 : ∀ v : ℝ, 0 < 1 + 2 * r * Real.cos v + r ^ 2 := by
      intro v
      have h1 : |r * Real.cos v| ≤ |r| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_cos_le_one v)
      have h2 : -|r| ≤ r * Real.cos v := (abs_le.mp h1).1
      have hpos : 0 < 1 + r * Real.cos v := by linarith
      have hsq : 1 + 2 * r * Real.cos v + r ^ 2 = (1 + r * Real.cos v) ^ 2 + (r * Real.sin v) ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq v]
      rw [hsq]; positivity
    have hrew : ∀ v : ℝ,
        Real.sin v ^ 2 / (1 + 2 * r * Real.cos v + r ^ 2) =
        (1 / (4 * r ^ 2)) *
          ((1 + r ^ 2 - 2 * r * Real.cos v) -
            (1 - r ^ 2) * ((1 - r ^ 2) / (1 + 2 * r * Real.cos v + r ^ 2))) := by
      intro v
      have hd := (hden2 v).ne'
      have h4r : 4 * r ^ 2 ≠ 0 := by positivity
      field_simp [hd, h4r]
      nlinarith [Real.sin_sq_add_cos_sq v]
    simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul]
    have hi1 : IntervalIntegrable (fun v => 1 + r ^ 2 - 2 * r * Real.cos v) volume 0 Real.pi :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun v => (1 - r ^ 2) * ((1 - r ^ 2) / (1 + 2 * r * Real.cos v + r ^ 2))) volume 0 Real.pi := by
      apply Continuous.intervalIntegrable
      exact continuous_const.mul (continuous_const.div (by fun_prop) (fun v => (hden2 v).ne'))
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul, poisson_integral hr]
    have hcos : ∫ v in (0 : ℝ)..Real.pi, (1 + r ^ 2 - 2 * r * Real.cos v) =
        (1 + r ^ 2) * Real.pi := by
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_cos]
      simp [sub_zero, mul_comm]
    rw [hcos]
    field_simp [hr0]
    ring
lemma det_complex_smul (c : ℂ) :
    ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ).det = ‖c‖ ^ 2 := by
  change LinearMap.det (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :
    ℂ →ₗ[ℝ] ℂ) = ‖c‖ ^ 2
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  have h0 : (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
      (Complex.basisOneI 0) = c := by
    simp [Complex.coe_basisOneI]
  have h1 : (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
      (Complex.basisOneI 1) = c * Complex.I := by
    simp [Complex.coe_basisOneI]
  simp only [LinearMap.toMatrix_apply, h0, h1, Complex.coe_basisOneI_repr,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring
lemma hasFDerivAt_of_hasDerivAt_complex {f : ℂ → ℂ} {c z : ℂ}
    (hf : HasDerivAt f c z) :
    HasFDerivAt f ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) z := by
  have h1 : HasFDerivAt f (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c) z := hf.hasFDerivAt
  have heq : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c) =
      c • ContinuousLinearMap.id ℂ ℂ := by
    ext
    simp [mul_comm]
  rw [heq] at h1
  exact h1.restrictScalars ℝ
private lemma integral_sin_sq_div_add_cos_pi {A B : ℝ} (hAB : |B| < A) :
    ∫ v in (0 : ℝ)..Real.pi, Real.sin v ^ 2 / (A + B * Real.cos v) =
      Real.pi / (A + Real.sqrt (A ^ 2 - B ^ 2)) := by
  have hA0 : 0 < A := lt_of_le_of_lt (abs_nonneg B) hAB
  have hA2B2 : 0 < A ^ 2 - B ^ 2 := by
    have : B ^ 2 < A ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hA0])
    linarith
  let D : ℝ := A + Real.sqrt (A ^ 2 - B ^ 2)
  have hD0 : 0 < D := by dsimp [D]; positivity
  let r : ℝ := B / D
  have hr_abs : |r| < 1 := by
    dsimp [r, D]
    rw [abs_div, abs_of_pos hD0, div_lt_one hD0]
    linarith [Real.sqrt_pos.mpr hA2B2]
  have hrel : ∀ v : ℝ,
      A + B * Real.cos v = (D / 2) * (1 + 2 * r * Real.cos v + r ^ 2) := by
    intro v
    have hsq : Real.sqrt (A ^ 2 - B ^ 2) ^ 2 = A ^ 2 - B ^ 2 := Real.sq_sqrt hA2B2.le
    dsimp [r]
    have hDne : D ≠ 0 := hD0.ne'
    field_simp [hDne]
    dsimp [D]
    nlinarith [hsq]
  have hrew : ∀ v : ℝ, Real.sin v ^ 2 / (A + B * Real.cos v) =
      (2 / D) * (Real.sin v ^ 2 / (1 + 2 * r * Real.cos v + r ^ 2)) := by
    intro v
    rw [hrel v]
    have hDne : D ≠ 0 := hD0.ne'
    field_simp [hDne]
  simp_rw [hrew]
  rw [intervalIntegral.integral_const_mul, sin_sq_div_poisson hr_abs]
  dsimp [D]
  field_simp [hD0.ne']
lemma image_cos_Ioo : Real.cos '' Ioo 0 Real.pi = Ioo (-1) 1 := by
  ext y
  constructor
  · rintro ⟨θ, ⟨h0, hπ⟩, rfl⟩
    constructor
    · have := Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hπ
      rwa [Real.cos_pi] at this
    · have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ.le h0
      rwa [Real.cos_zero] at this
  · rintro ⟨h1, h2⟩
    exact ⟨Real.arccos y, ⟨Real.arccos_pos.mpr h2, Real.arccos_lt_pi.mpr h1⟩,
      Real.cos_arccos h1.le h2.le⟩
lemma lintegral_cos_subst (g : ℝ → ℝ≥0∞) :
    ∫⁻ y in Ioo (-1) 1, g y =
      ∫⁻ θ in Ioo 0 Real.pi, ENNReal.ofReal (Real.sin θ) * g (Real.cos θ) := by
  rw [← image_cos_Ioo]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (f' := fun θ => -Real.sin θ)
    (fun θ _ => (Real.hasDerivAt_cos θ).hasDerivWithinAt)
    (Real.injOn_cos.mono Ioo_subset_Icc_self)]
  refine setLIntegral_congr_fun measurableSet_Ioo (fun θ hθ => ?_)
  rw [abs_neg, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)]
lemma lintegral_scale_subst {lam : ℝ} (hl : 0 < lam) (A B : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ y in Ioo (lam * A) (lam * B), g y =
      ENNReal.ofReal lam * ∫⁻ Y in Ioo A B, g (lam * Y) := by
  rw [← Set.image_mul_left_Ioo hl]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (f' := fun _ => lam)
    (fun Y _ => by simpa using ((hasDerivAt_id Y).const_mul lam).hasDerivWithinAt)
    ((mul_right_injective₀ hl.ne').injOn)]
  rw [abs_of_pos hl, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
lemma lintegral_reflect_subst (c A B : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ y in Ioo (c - B) (c - A), g y = ∫⁻ Y in Ioo A B, g (c - Y) := by
  rw [← Set.image_const_sub_Ioo]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (f' := fun _ => -1)
    (fun Y _ => by simpa using ((hasDerivAt_id Y).const_sub c).hasDerivWithinAt)
    ((sub_right_injective).injOn)]
  simp
noncomputable def Lam (d q : ℝ) : ℝ := 1 / (d + Real.sqrt (d ^ 2 - q))
lemma semicircle_stieltjes {d h : ℝ} (hdh : |h| < d) :
    ∫⁻ y in Ioo (-1) 1, ENNReal.ofReal (Real.sqrt (1 - y ^ 2) / (d - h * y)) =
      ENNReal.ofReal (Real.pi * Lam d (h ^ 2)) := by
  have hd0 : 0 < d := lt_of_le_of_lt (abs_nonneg h) hdh
  have hden : ∀ v : ℝ, 0 < d + (-h) * Real.cos v := by
    intro v
    have h1 : |(-h) * Real.cos v| ≤ |h| := by
      rw [abs_mul, abs_neg]
      exact mul_le_of_le_one_right (abs_nonneg h) (Real.abs_cos_le_one v)
    have h2 : -|h| ≤ (-h) * Real.cos v := (abs_le.mp h1).1
    linarith
  rw [lintegral_cos_subst]
  have hpt : ∀ θ ∈ Ioo 0 Real.pi,
      ENNReal.ofReal (Real.sin θ) *
          ENNReal.ofReal (Real.sqrt (1 - Real.cos θ ^ 2) / (d - h * Real.cos θ)) =
        ENNReal.ofReal (Real.sin θ ^ 2 / (d + (-h) * Real.cos θ)) := by
    intro θ hθ
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    rw [← ENNReal.ofReal_mul hs.le]
    congr 1
    have hsq : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
      rw [← Real.sin_sq, Real.sqrt_sq hs.le]
    rw [hsq]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hpt]
  have hcont : Continuous (fun v => Real.sin v ^ 2 / (d + (-h) * Real.cos v)) :=
    (by fun_prop : Continuous _).div (by fun_prop) (fun v => (hden v).ne')
  have hint : IntegrableOn (fun v => Real.sin v ^ 2 / (d + (-h) * Real.cos v))
      (Ioo 0 Real.pi) volume :=
    (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)]
      fun v => Real.sin v ^ 2 / (d + (-h) * Real.cos v) :=
    Filter.Eventually.of_forall fun v => div_nonneg (sq_nonneg _) (hden v).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_sin_sq_div_add_cos_pi (by rwa [abs_neg])]
  unfold Lam
  congr 1
  rw [neg_sq]
  ring
lemma cs_bound {a b x : ℝ} (hab : a ^ 2 + b ^ 2 ≤ 1) (hx : x ^ 2 ≤ 1) :
    |a| * |x| + |b| * Real.sqrt (1 - x ^ 2) ≤ 1 := by
  have hs : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ Real.sqrt (1 - x ^ 2) := Real.sqrt_nonneg _
  have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a
  have hb2 : |b| ^ 2 = b ^ 2 := sq_abs b
  have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
  have h1 : (|a| * |x| + |b| * Real.sqrt (1 - x ^ 2)) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (|a| * Real.sqrt (1 - x ^ 2) - |b| * |x|)]
  have h0 : 0 ≤ |a| * |x| + |b| * Real.sqrt (1 - x ^ 2) := by positivity
  nlinarith
noncomputable def LHSv (C a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ v in Ioo 0 (2 * Real.pi),
    ENNReal.ofReal (Real.sin v ^ 2 * Lam (C + a * Real.cos v) (b ^ 2 * Real.sin v ^ 2))
noncomputable def LHSx (C a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioo (-1) 1,
    ENNReal.ofReal (Real.sqrt (1 - x ^ 2) * Lam (C + a * x) (b ^ 2 * (1 - x ^ 2)))
lemma LHSv_eq (C a b : ℝ) : LHSv C a b = 2 * LHSx C a b := by
  unfold LHSv LHSx
  set g : ℝ → ℝ≥0∞ := fun v =>
    ENNReal.ofReal (Real.sin v ^ 2 * Lam (C + a * Real.cos v) (b ^ 2 * Real.sin v ^ 2)) with hg
  have hpi := Real.pi_pos
  have hsplit : ∫⁻ v in Ioo 0 (2 * Real.pi), g v =
      (∫⁻ v in Ioo 0 Real.pi, g v) + ∫⁻ v in Ioo Real.pi (2 * Real.pi), g v := by
    calc ∫⁻ v in Ioo 0 (2 * Real.pi), g v
        = ∫⁻ v in Ioo 0 Real.pi ∪ Ico Real.pi (2 * Real.pi), g v := by
          rw [Set.Ioo_union_Ico_eq_Ioo hpi (by linarith : Real.pi ≤ 2 * Real.pi)]
      _ = (∫⁻ v in Ioo 0 Real.pi, g v) + ∫⁻ v in Ico Real.pi (2 * Real.pi), g v :=
          lintegral_union measurableSet_Ico
            (Set.disjoint_left.mpr (fun x h1 h2 => lt_irrefl _ (h1.2.trans_le h2.1)))
      _ = (∫⁻ v in Ioo 0 Real.pi, g v) + ∫⁻ v in Ioo Real.pi (2 * Real.pi), g v := by
          congr 1
          exact (setLIntegral_congr Ioo_ae_eq_Ico).symm
  have hrefl : ∫⁻ v in Ioo Real.pi (2 * Real.pi), g v = ∫⁻ v in Ioo 0 Real.pi, g v := by
    have h := lintegral_reflect_subst (2 * Real.pi) 0 Real.pi g
    rw [show 2 * Real.pi - Real.pi = Real.pi by ring, sub_zero] at h
    rw [h]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun v _ => ?_)
    simp only [hg, Real.sin_two_pi_sub, Real.cos_two_pi_sub, neg_sq]
  have hhalf : ∫⁻ v in Ioo 0 Real.pi, g v = ∫⁻ x in Ioo (-1) 1,
      ENNReal.ofReal (Real.sqrt (1 - x ^ 2) * Lam (C + a * x) (b ^ 2 * (1 - x ^ 2))) := by
    rw [lintegral_cos_subst]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun θ hθ => ?_)
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hsq : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
      rw [← Real.sin_sq, Real.sqrt_sq hs.le]
    simp only [hg]
    rw [← ENNReal.ofReal_mul hs.le, hsq, ← Real.sin_sq]
    congr 1
    ring
  rw [hsplit, hrefl, hhalf]
  ring
noncomputable def Qxy (C a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioo (-1) 1, ∫⁻ y in Ioo (-1) 1,
    ENNReal.ofReal (Real.sqrt (1 - x ^ 2) *
      (Real.sqrt (1 - y ^ 2) / (C + a * x - b * Real.sqrt (1 - x ^ 2) * y)))
lemma denom_pos {C a b x : ℝ} (hC : 1 < C) (hab : a ^ 2 + b ^ 2 ≤ 1) (hx : x ^ 2 ≤ 1) :
    |b * Real.sqrt (1 - x ^ 2)| < C + a * x := by
  have hcs := cs_bound hab hx
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have : -(|a| * |x|) ≤ a * x := by rw [← abs_mul]; exact neg_abs_le _
  linarith
lemma LHSx_eq {C a b : ℝ} (hC : 1 < C) (hab : a ^ 2 + b ^ 2 ≤ 1) :
    ENNReal.ofReal Real.pi * LHSx C a b = Qxy C a b := by
  unfold LHSx Qxy
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo (fun x hx => ?_)
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  have hs0 : 0 ≤ Real.sqrt (1 - x ^ 2) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by linarith)
  have hst := semicircle_stieltjes (denom_pos hC hab hx2)
  have hpt : ∀ y : ℝ, ENNReal.ofReal (Real.sqrt (1 - x ^ 2) *
      (Real.sqrt (1 - y ^ 2) / (C + a * x - b * Real.sqrt (1 - x ^ 2) * y))) =
      ENNReal.ofReal (Real.sqrt (1 - x ^ 2)) *
        ENNReal.ofReal (Real.sqrt (1 - y ^ 2) /
          ((C + a * x) - (b * Real.sqrt (1 - x ^ 2)) * y)) := by
    intro y
    rw [← ENNReal.ofReal_mul hs0]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hst,
    ← ENNReal.ofReal_mul Real.pi_pos.le, ← ENNReal.ofReal_mul hs0]
  congr 1
  rw [mul_pow, hs2]
  ring
lemma mem_Ioo_sqrt_iff {u Y : ℝ} (hu : 0 ≤ u) :
    Y ∈ Ioo (-Real.sqrt u) (Real.sqrt u) ↔ Y ^ 2 < u := by
  constructor
  · rintro ⟨h1, h2⟩
    have := sq_lt_sq' h1 h2
    rwa [Real.sq_sqrt hu] at this
  · intro h
    have h' : Y ^ 2 < Real.sqrt u ^ 2 := by rwa [Real.sq_sqrt hu]
    exact abs_lt_of_sq_lt_sq' h' (Real.sqrt_nonneg u)
lemma ofReal_sqrt_eq_lintegral {y : ℝ} (_hy : y ^ 2 ≤ 1) :
    ENNReal.ofReal (Real.sqrt (1 - y ^ 2)) =
      ∫⁻ s in Ioo 0 1, (if s ^ 2 + y ^ 2 < 1 then (1 : ℝ≥0∞) else 0) := by
  have hr1 : Real.sqrt (1 - y ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith
  have hpt : ∀ s ∈ Ioo (0 : ℝ) 1, (if s ^ 2 + y ^ 2 < 1 then (1 : ℝ≥0∞) else 0) =
      (Ioo 0 (Real.sqrt (1 - y ^ 2))).indicator 1 s := by
    intro s hs
    rw [Set.indicator_apply]
    have hiff : s ^ 2 + y ^ 2 < 1 ↔ s ∈ Ioo 0 (Real.sqrt (1 - y ^ 2)) := by
      constructor
      · intro h
        exact ⟨hs.1, (Real.lt_sqrt hs.1.le).mpr (by linarith)⟩
      · intro h
        have := (Real.lt_sqrt hs.1.le).mp h.2
        linarith
    by_cases h : s ^ 2 + y ^ 2 < 1
    · rw [if_pos h, if_pos (hiff.mp h)]; rfl
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  rw [setLIntegral_congr_fun measurableSet_Ioo hpt, lintegral_indicator_one measurableSet_Ioo,
    Measure.restrict_apply measurableSet_Ioo]
  rw [Set.inter_eq_left.mpr (Ioo_subset_Ioo le_rfl hr1), Real.volume_Ioo, sub_zero]
noncomputable def Kf (C α β x Y : ℝ) : ℝ≥0∞ :=
  if x ^ 2 + Y ^ 2 < 1 then ENNReal.ofReal (1 / (C + α * x - β * Y)) else 0
lemma inner_y_eq {C a b x : ℝ} (hx : x ^ 2 < 1) :
    ∫⁻ y in Ioo (-1) 1, ENNReal.ofReal (Real.sqrt (1 - x ^ 2) *
      (Real.sqrt (1 - y ^ 2) / (C + a * x - b * Real.sqrt (1 - x ^ 2) * y))) =
    ∫⁻ s in Ioo 0 1, ENNReal.ofReal (Real.sqrt (1 - s ^ 2)) *
      ∫⁻ Y, Kf C a (b * Real.sqrt (1 - s ^ 2)) x Y := by
  have hρ0 : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr (by linarith)
  set ρ := Real.sqrt (1 - x ^ 2) with hρ
  set f : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (ρ / (C + a * x - b * ρ * y)) with hf
  have step1 : ∀ y ∈ Ioo (-1 : ℝ) 1,
      ENNReal.ofReal (ρ * (Real.sqrt (1 - y ^ 2) / (C + a * x - b * ρ * y))) =
      ∫⁻ s in Ioo 0 1, (if s ^ 2 + y ^ 2 < 1 then f y else 0) := by
    intro y hy
    have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
    have hmul : ∀ s : ℝ, (if s ^ 2 + y ^ 2 < 1 then f y else 0) =
        (if s ^ 2 + y ^ 2 < 1 then (1 : ℝ≥0∞) else 0) * f y := by
      intro s; split_ifs <;> simp
    simp_rw [hmul]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← ofReal_sqrt_eq_lintegral hy2,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    congr 1
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioo step1]
  rw [lintegral_lintegral_swap]
  swap
  · apply Measurable.aemeasurable
    exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop)
      measurable_const
  refine setLIntegral_congr_fun measurableSet_Ioo (fun s hs => ?_)
  have hs2 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hr0 : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hs.1, hs.2])
  set r := Real.sqrt (1 - s ^ 2) with hr
  have hr1 : r ≤ 1 := by rw [hr, Real.sqrt_le_one]; nlinarith [sq_nonneg s]
  have hA : ∫⁻ y in Ioo (-1) 1, (if s ^ 2 + y ^ 2 < 1 then f y else 0) =
      ∫⁻ y in Ioo (-r) r, f y := by
    have hpt : ∀ y ∈ Ioo (-1 : ℝ) 1, (if s ^ 2 + y ^ 2 < 1 then f y else 0) =
        (Ioo (-r) r).indicator f y := by
      intro y _
      rw [Set.indicator_apply]
      have hiff : s ^ 2 + y ^ 2 < 1 ↔ y ∈ Ioo (-r) r := by
        rw [hr, mem_Ioo_sqrt_iff hs2]; constructor <;> intro h <;> linarith
      by_cases h : s ^ 2 + y ^ 2 < 1
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
    rw [setLIntegral_congr_fun measurableSet_Ioo hpt, setLIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_left.mpr (Ioo_subset_Ioo (by linarith) hr1)]
  have hB : ∫⁻ y in Ioo (-r) r, f y =
      ENNReal.ofReal r * ∫⁻ Y in Ioo (-ρ) ρ, ENNReal.ofReal (1 / (C + a * x - (b * r) * Y)) := by
    have hl : 0 < r / ρ := div_pos hr0 hρ0
    have hI : Ioo (-r) r = Ioo ((r / ρ) * (-ρ)) ((r / ρ) * ρ) := by
      congr 1 <;> field_simp
    rw [hI, lintegral_scale_subst hl, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun Y _ => ?_)
    rw [hf]
    simp only
    rw [← ENNReal.ofReal_mul hl.le, ← ENNReal.ofReal_mul hr0.le]
    congr 1
    have h1 : b * ρ * (r / ρ * Y) = b * r * Y := by field_simp
    rw [h1]
    field_simp
  have hC : ∫⁻ Y in Ioo (-ρ) ρ, ENNReal.ofReal (1 / (C + a * x - (b * r) * Y)) =
      ∫⁻ Y, Kf C a (b * r) x Y := by
    rw [← lintegral_indicator measurableSet_Ioo]
    congr 1
    ext Y
    unfold Kf
    rw [Set.indicator_apply]
    have hx2 : 0 ≤ 1 - x ^ 2 := by linarith
    have hiff : x ^ 2 + Y ^ 2 < 1 ↔ Y ∈ Ioo (-ρ) ρ := by
      rw [hρ, mem_Ioo_sqrt_iff hx2]; constructor <;> intro h <;> linarith
    by_cases h : x ^ 2 + Y ^ 2 < 1
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  rw [hA, hB, hC]
noncomputable def Dk (C α β : ℝ) : ℝ≥0∞ := ∫⁻ x, ∫⁻ Y, Kf C α β x Y
lemma Qxy_eq {C a b : ℝ} :
    Qxy C a b = ∫⁻ s in Ioo 0 1,
      ENNReal.ofReal (Real.sqrt (1 - s ^ 2)) * Dk C a (b * Real.sqrt (1 - s ^ 2)) := by
  unfold Qxy
  rw [setLIntegral_congr_fun measurableSet_Ioo
    (fun x hx => inner_y_eq (C := C) (a := a) (b := b) (by nlinarith [hx.1, hx.2]))]
  have hzero : ∀ x : ℝ, x ∉ Ioo (-1 : ℝ) 1 → ∀ s Y : ℝ,
      Kf C a (b * Real.sqrt (1 - s ^ 2)) x Y = 0 := by
    intro x hx s Y
    unfold Kf
    have hx1 : 1 ≤ x ^ 2 := by
      by_contra hcon
      push_neg at hcon
      exact hx ⟨by nlinarith, by nlinarith⟩
    rw [if_neg (by nlinarith [sq_nonneg Y])]
  rw [setLIntegral_eq_of_support_subset]
  swap
  · intro x hx
    by_contra hcon
    apply hx
    simp only
    have : ∀ s, ENNReal.ofReal (Real.sqrt (1 - s ^ 2)) *
        ∫⁻ Y, Kf C a (b * Real.sqrt (1 - s ^ 2)) x Y = 0 := by
      intro s
      simp [hzero x hcon s]
    simp [this]
  rw [lintegral_lintegral_swap]
  swap
  · apply Measurable.aemeasurable
    apply Measurable.mul (by fun_prop)
    have hK : Measurable (fun q : (ℝ × ℝ) × ℝ =>
        Kf C a (b * Real.sqrt (1 - q.1.2 ^ 2)) q.1.1 q.2) := by
      unfold Kf
      exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop)
        measurable_const
    exact hK.lintegral_prod_right'
  refine setLIntegral_congr_fun measurableSet_Ioo (fun s _ => ?_)
  unfold Dk
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
noncomputable def Dball (C : ℝ) (ω : ℂ) : ℝ≥0∞ :=
  ∫⁻ p : ℂ, if ‖p‖ < 1 then ENNReal.ofReal (1 / (C + (ω * p).re)) else 0
lemma Dk_eq (C α β : ℝ) : Dk C α β = Dball C ⟨α, β⟩ := by
  have hmeas : Measurable (fun q : ℝ × ℝ => Kf C α β q.1 q.2) := by
    unfold Kf
    exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop)
      measurable_const
  have h1 : Dk C α β = ∫⁻ q : ℝ × ℝ, Kf C α β q.1 q.2 := by
    unfold Dk
    rw [Measure.volume_eq_prod, lintegral_prod _ hmeas.aemeasurable]
  have h2 : ∫⁻ q : ℝ × ℝ, Kf C α β q.1 q.2 = ∫⁻ p : ℂ, Kf C α β p.re p.im :=
    (Complex.volume_preserving_equiv_real_prod.lintegral_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding (fun q => Kf C α β q.1 q.2)).symm
  rw [h1, h2]
  unfold Dball Kf
  congr 1
  ext p
  have hn : ‖p‖ < 1 ↔ p.re ^ 2 + p.im ^ 2 < 1 := by
    have h := Complex.sq_norm p
    rw [Complex.normSq_apply] at h
    constructor
    · intro hp
      have : ‖p‖ ^ 2 < 1 := by
        have h0 := norm_nonneg p
        nlinarith
      nlinarith
    · intro hp
      have h0 := norm_nonneg p
      by_contra hcon
      push_neg at hcon
      nlinarith
  have hre : ((⟨α, β⟩ : ℂ) * p).re = α * p.re - β * p.im := by
    simp [Complex.mul_re]
  by_cases h : p.re ^ 2 + p.im ^ 2 < 1
  · rw [if_pos h, if_pos (hn.mpr h), hre]
    congr 2
    ring
  · rw [if_neg h, if_neg (fun h' => h (hn.mp h'))]
lemma lintegral_rot (c : ℂ) (hc : ‖c‖ = 1) (g : ℂ → ℝ≥0∞) :
    ∫⁻ p, g (c * p) = ∫⁻ p, g p := by
  have hc0 : c ≠ 0 := by
    intro h; rw [h, norm_zero] at hc; exact zero_ne_one hc
  have hT_img : (fun w => c * w) '' Set.univ = Set.univ := by
    ext z
    simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact ⟨c⁻¹ * z, by rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]⟩
  have hT_inj : Set.InjOn (fun w => c * w) Set.univ :=
    fun x _ y _ h => mul_left_cancel₀ hc0 h
  have hT_deriv : ∀ w ∈ (Set.univ : Set ℂ), HasFDerivWithinAt (fun w => c * w)
      ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) Set.univ w := by
    intro w _
    have hd : HasDerivAt (fun w => c * w) c w := by
      simpa using (hasDerivAt_id w).const_mul c
    exact (hasFDerivAt_of_hasDerivAt_complex hd).hasFDerivWithinAt
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := (volume : Measure ℂ))
    MeasurableSet.univ hT_deriv hT_inj g
  rw [hT_img, Measure.restrict_univ] at hcov
  rw [hcov, det_complex_smul, hc]
  simp
lemma Dball_rot (C : ℝ) (ω c : ℂ) (hc : ‖c‖ = 1) : Dball C (ω * c) = Dball C ω := by
  unfold Dball
  have h := lintegral_rot c hc (fun p : ℂ =>
    if ‖p‖ < 1 then ENNReal.ofReal (1 / (C + (ω * p).re)) else 0)
  rw [← h]
  refine lintegral_congr (fun p => ?_)
  simp only [norm_mul, hc, one_mul, mul_assoc]
lemma Dball_norm (C : ℝ) (ω : ℂ) : Dball C ω = Dball C (‖ω‖ : ℂ) := by
  by_cases hω : ω = 0
  · subst hω; simp
  · have hn : 0 < ‖ω‖ := norm_pos_iff.mpr hω
    have hc : ‖(starRingEnd ℂ ω) / (‖ω‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hn.le,
        div_self hn.ne']
    have hmul : ω * ((starRingEnd ℂ ω) / (‖ω‖ : ℂ)) = (‖ω‖ : ℂ) := by
      rw [mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have : (‖ω‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
      push_cast
      ring
    rw [← Dball_rot C ω _ hc, hmul]
lemma Dball_neg (C : ℝ) (ω : ℂ) : Dball C (-ω) = Dball C ω := by
  have h := Dball_rot C ω (-1) (by simp)
  rwa [mul_neg_one] at h
lemma Dball_meas (C : ℝ) (ω : ℂ) : Measurable (fun p : ℂ =>
    if ‖p‖ < 1 then ENNReal.ofReal (1 / (C + (ω * p).re)) else 0) :=
  Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) measurable_const
lemma Dball_sym {C ρ : ℝ} (hC : 1 < C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    Dball C (ρ : ℂ) + Dball C (ρ : ℂ) = ∫⁻ p : ℂ,
      if ‖p‖ < 1 then ENNReal.ofReal (2 * C / (C ^ 2 - ρ ^ 2 * p.re ^ 2)) else 0 := by
  nth_rewrite 2 [← Dball_neg]
  unfold Dball
  rw [← lintegral_add_left (Dball_meas C _)]
  congr 1
  ext p
  by_cases h : ‖p‖ < 1
  · rw [if_pos h, if_pos h, if_pos h]
    have hre : |p.re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm p) h
    have hb : |ρ * p.re| < 1 := by
      rw [abs_mul, abs_of_nonneg hρ0]
      nlinarith [abs_nonneg p.re]
    have h1 : 0 < C + ρ * p.re := by linarith [neg_abs_le (ρ * p.re)]
    have h2 : 0 < C - ρ * p.re := by linarith [le_abs_self (ρ * p.re)]
    have e1 : ((ρ : ℂ) * p).re = ρ * p.re := by simp
    have e2 : (-(ρ : ℂ) * p).re = -(ρ * p.re) := by simp
    rw [e1, e2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have hpos : 0 < C ^ 2 - ρ ^ 2 * p.re ^ 2 := by
      have : C ^ 2 - ρ ^ 2 * p.re ^ 2 = (C + ρ * p.re) * (C - ρ * p.re) := by ring
      rw [this]; exact mul_pos h1 h2
    have h2' : 0 < C + -(ρ * p.re) := by linarith
    rw [div_add_div _ _ h1.ne' h2'.ne', div_eq_div_iff (mul_pos h1 h2').ne' hpos.ne']
    ring
  · rw [if_neg h, if_neg h, if_neg h, add_zero]
lemma Dball_mono_real {C ρ ρ' : ℝ} (hC : 1 < C) (hρ0 : 0 ≤ ρ) (h : ρ ≤ ρ') (h1 : ρ' ≤ 1) :
    Dball C (ρ : ℂ) ≤ Dball C (ρ' : ℂ) := by
  have key : Dball C (ρ : ℂ) + Dball C (ρ : ℂ) ≤ Dball C (ρ' : ℂ) + Dball C (ρ' : ℂ) := by
    rw [Dball_sym hC hρ0 (h.trans h1), Dball_sym hC (hρ0.trans h) h1]
    apply lintegral_mono
    intro p
    dsimp only
    by_cases hp : ‖p‖ < 1
    · rw [if_pos hp, if_pos hp]
      apply ENNReal.ofReal_le_ofReal
      have hre : |p.re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm p) hp
      have hx2 : p.re ^ 2 < 1 := by
        have := sq_abs p.re; nlinarith [abs_nonneg p.re]
      have hρ2 : ρ ^ 2 ≤ ρ' ^ 2 := pow_le_pow_left₀ hρ0 h 2
      have hρ'2 : ρ' ^ 2 ≤ 1 := by nlinarith
      have hpos : 0 < C ^ 2 - ρ' ^ 2 * p.re ^ 2 := by
        nlinarith [sq_nonneg p.re, mul_le_mul hρ'2 hx2.le (sq_nonneg _) zero_le_one]
      apply div_le_div_of_nonneg_left (by linarith) hpos
      nlinarith [mul_le_mul_of_nonneg_right hρ2 (sq_nonneg p.re)]
    · rw [if_neg hp, if_neg hp]
  have h2 : (2 : ℝ≥0∞) * Dball C (ρ : ℂ) ≤ 2 * Dball C (ρ' : ℂ) := by
    rw [two_mul, two_mul]; exact key
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp h2
lemma Dball_mono {C : ℝ} (hC : 1 < C) {ω ω' : ℂ} (h : ‖ω‖ ≤ ‖ω'‖) (h1 : ‖ω'‖ ≤ 1) :
    Dball C ω ≤ Dball C ω' := by
  rw [Dball_norm C ω, Dball_norm C ω']
  exact Dball_mono_real hC (norm_nonneg _) h h1
lemma LHSv_formula {C a b : ℝ} (hC : 1 < C) (hab : a ^ 2 + b ^ 2 ≤ 1) :
    ENNReal.ofReal Real.pi * LHSv C a b = 2 * ∫⁻ s in Ioo 0 1,
      ENNReal.ofReal (Real.sqrt (1 - s ^ 2)) * Dball C ⟨a, b * Real.sqrt (1 - s ^ 2)⟩ := by
  rw [LHSv_eq, mul_left_comm, LHSx_eq hC hab, Qxy_eq]
  simp_rw [Dk_eq]
lemma normsq_mk (x y : ℝ) : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_mk]; ring
theorem main_comparison {C a b : ℝ} (hC : 1 < C) (hab : a ^ 2 + b ^ 2 = 1) :
    LHSv C 0 1 ≤ LHSv C a b := by
  have h1 := LHSv_formula hC (a := 0) (b := 1) (by norm_num)
  have h2 := LHSv_formula hC hab.le
  have hle : ENNReal.ofReal Real.pi * LHSv C 0 1 ≤ ENNReal.ofReal Real.pi * LHSv C a b := by
    rw [h1, h2]
    refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioo (fun s hs => ?_))
    refine mul_le_mul' le_rfl ?_
    apply Dball_mono hC
    · have hs2 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have hsq := Real.sq_sqrt hs2
      have hb2 : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg a]
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), normsq_mk, normsq_mk]
      rw [mul_pow, hsq]
      nlinarith [sq_nonneg a, sq_nonneg s, mul_le_mul_of_nonneg_right hb2 (sq_nonneg s)]
    · have hs2 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have hsq := Real.sq_sqrt hs2
      rw [← sq_le_one_iff₀ (norm_nonneg _), normsq_mk, mul_pow, hsq]
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg s, mul_nonneg (sq_nonneg b) (sq_nonneg s)]
  exact (ENNReal.mul_le_mul_iff_right (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top).mp hle
end Erdos114H3A
namespace Erdos114H2Proof
open MeasureTheory Set
open scoped ENNReal
def PairBound : Prop :=
  ∀ (α β : ℝ), 0 ≤ α → 0 ≤ β → ∀ p q : ℂ,
    ENNReal.ofReal (Real.pi * (913 / 500) * (α * β / (α + β)) * ‖p - q‖) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal (α * ‖(z - p)⁻¹‖ + β * ‖(z - q)⁻¹‖ -
        ‖(α : ℂ) * (z - p)⁻¹ + (β : ℂ) * (z - q)⁻¹‖)
private lemma gEll_eq {t u v η σ : ℝ} (ht : 0 < t) (hη : η * (1 + t) = t - 1) (_hσ0 : 0 ≤ σ)
    (hσ : σ ^ 2 * (1 + t) ^ 2 = 4 * t) :
    gEll t u v = 2 * t / (1 + t) *
      (Real.sin v ^ 2 * Erdos114H3A.Lam (Real.cosh u + η * Real.cos v)
        (σ ^ 2 * Real.sin v ^ 2)) := by
  have hsq : (((1 + t) * Real.cosh u + (t - 1) * Real.cos v) / 2) ^ 2 -
      ‖(Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1) +
        (t : ℂ) * Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 = t * Real.sin v ^ 2 :=
    elliptic_sq_diff t u v
  have hX0 : 0 ≤ ‖(Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1) +
        (t : ℂ) * Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖ := norm_nonneg _
  have hdef : gEll t u v = ((1 + t) * Real.cosh u + (t - 1) * Real.cos v) / 2 -
      ‖(Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1) +
        (t : ℂ) * Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖ := rfl
  rw [hdef]
  set X := ‖(Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1) +
        (t : ℂ) * Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖ with hX
  set d := Real.cosh u + η * Real.cos v with hd
  have hL : ((1 + t) * Real.cosh u + (t - 1) * Real.cos v) / 2 = (1 + t) / 2 * d := by
    rw [hd, ← hη]; ring
  rw [hL] at hsq ⊢
  have ht' : t = ((1 + t) / 2) ^ 2 * σ ^ 2 := by nlinarith [hσ]
  have hQ : X ^ 2 = ((1 + t) / 2) ^ 2 * (d ^ 2 - σ ^ 2 * Real.sin v ^ 2) := by
    linear_combination (-1 : ℝ) * hsq - Real.sin v ^ 2 * ht'
  have h1t : 0 < (1 + t) / 2 := by linarith
  have hQ0 : 0 ≤ d ^ 2 - σ ^ 2 * Real.sin v ^ 2 := by
    by_contra hneg
    push_neg at hneg
    have : ((1 + t) / 2) ^ 2 * (d ^ 2 - σ ^ 2 * Real.sin v ^ 2) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hneg
    nlinarith [sq_nonneg X]
  have hXe : X = (1 + t) / 2 * Real.sqrt (d ^ 2 - σ ^ 2 * Real.sin v ^ 2) := by
    rw [← Real.sqrt_sq hX0, hQ, Real.sqrt_mul (by positivity), Real.sqrt_sq h1t.le]
  have hη1 : η < 1 := by nlinarith
  have hη2 : -1 < η := by nlinarith
  have hd0 : 0 < d := by
    have hc1 := Real.cos_le_one v
    have hc2 := Real.neg_one_le_cos v
    have hch := Real.one_le_cosh u
    rw [hd]
    nlinarith [mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 hη1.le),
      mul_nonneg (neg_le_iff_add_nonneg.1 hc2) (neg_lt_iff_pos_add.1 hη2).le]
  rw [hXe]
  unfold Erdos114H3A.Lam
  set q := Real.sqrt (d ^ 2 - σ ^ 2 * Real.sin v ^ 2) with hqdef
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = d ^ 2 - σ ^ 2 * Real.sin v ^ 2 := Real.sq_sqrt hQ0
  have hD : 0 < d + q := by linarith
  have hrhs : 2 * t / (1 + t) * (Real.sin v ^ 2 * (1 / (d + q))) =
      (2 * t * Real.sin v ^ 2) / ((1 + t) * (d + q)) := by
    field_simp
  rw [hrhs, eq_div_iff (mul_pos (by linarith) hD).ne']
  linear_combination (-(1 + t) ^ 2 / 2) * hq2 + (Real.sin v ^ 2 / 2) * hσ
private lemma inner_gEll_eq {t u η σ : ℝ} (ht : 0 < t) (hη : η * (1 + t) = t - 1)
    (hσ0 : 0 ≤ σ) (hσ : σ ^ 2 * (1 + t) ^ 2 = 4 * t) :
    ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (gEll t u v) =
      ENNReal.ofReal (2 * t / (1 + t)) * Erdos114H3A.LHSv (Real.cosh u) η σ := by
  unfold Erdos114H3A.LHSv
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr (fun v => ?_)
  rw [gEll_eq ht hη hσ0 hσ, ENNReal.ofReal_mul (by positivity)]
private lemma inner_compare {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    ENNReal.ofReal (2 * t / (1 + t)) *
        ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (gEll 1 u v) ≤
      ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (gEll t u v) := by
  have hcosh : 1 < Real.cosh u := by
    have h1 := Real.one_le_cosh u
    have hsh : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
    nlinarith [Real.cosh_sq_sub_sinh_sq u, hsh]
  have h1 := inner_gEll_eq (t := 1) (u := u) (η := 0) (σ := 1) one_pos (by norm_num)
    zero_le_one (by norm_num)
  have hst : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hst2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have h1t : 0 < 1 + t := by linarith
  have h2 := inner_gEll_eq (t := t) (u := u) (η := (t - 1) / (1 + t))
    (σ := 2 * Real.sqrt t / (1 + t)) ht (by field_simp) (by positivity)
    (by rw [div_pow, mul_pow, hst2]; field_simp; ring)
  rw [h1, h2]
  norm_num
  refine mul_le_mul' le_rfl (Erdos114H3A.main_comparison hcosh ?_)
  rw [div_pow, div_pow, mul_pow, hst2]
  field_simp
  ring
private lemma E2_sharp {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (913 / 500 * (t / (1 + t))) ≤ E2 t 0 1 := by
  refine le_trans ?_ (E2_ge_elliptic ht.le)
  have h1t : 0 < 1 + t := by linarith
  calc ENNReal.ofReal (913 / 500 * (t / (1 + t)))
      = ENNReal.ofReal (2 * t / (1 + t)) * ENNReal.ofReal (913 / 1000) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        ring
    _ ≤ ENNReal.ofReal (2 * t / (1 + t)) * ((ENNReal.ofReal Real.pi)⁻¹ *
          ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (gEll 1 u v)) := mul_le_mul' le_rfl elliptic_one_ge
    _ = (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ u in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (2 * t / (1 + t)) *
            ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (gEll 1 u v) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        ring
    _ ≤ (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ u in Set.Ioi (0 : ℝ),
          ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (gEll t u v) := by
        refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioi (fun u hu => ?_))
        exact inner_compare ht hu
theorem pair_bound : PairBound := by
  intro α β hα hβ p q
  rcases hα.eq_or_lt with h0 | hαpos
  · subst h0; simp
  rcases hβ.eq_or_lt with h0 | hβpos
  · subst h0; simp
  set t := β / α with htdef
  have ht : 0 < t := div_pos hβpos hαpos
  have hpt : ∀ z : ℂ, ENNReal.ofReal (α * ‖(z - p)⁻¹‖ + β * ‖(z - q)⁻¹‖ -
      ‖(α : ℂ) * (z - p)⁻¹ + (β : ℂ) * (z - q)⁻¹‖) =
      ENNReal.ofReal α * ENNReal.ofReal (f2 t p q z) := by
    intro z
    rw [← ENNReal.ofReal_mul hαpos.le]
    congr 1
    unfold f2
    have hc : (α : ℂ) * (z - p)⁻¹ + (β : ℂ) * (z - q)⁻¹ =
        (α : ℂ) * (1 / (z - p) + (t : ℂ) * (1 / (z - q))) := by
      have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hαpos.ne'
      have hab : (α : ℂ) * ((β : ℂ) / (α : ℂ)) = β := by field_simp
      rw [htdef]
      push_cast
      linear_combination (-(1 / (z - q))) * hab
    rw [hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hαpos.le, one_div, one_div]
    rw [htdef]
    field_simp
  rw [lintegral_congr hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hE : ∫⁻ z, ENNReal.ofReal (f2 t p q z) = ENNReal.ofReal Real.pi * E2 t p q := by
    unfold E2
    rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top,
      one_mul]
  rw [hE, E2_scale ht.le]
  calc ENNReal.ofReal (Real.pi * (913 / 500) * (α * β / (α + β)) * ‖p - q‖)
      = ENNReal.ofReal α * (ENNReal.ofReal Real.pi * (ENNReal.ofReal ‖q - p‖ *
          ENNReal.ofReal (913 / 500 * (t / (1 + t))))) := by
        rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul Real.pi_pos.le,
          ← ENNReal.ofReal_mul hαpos.le]
        congr 1
        rw [norm_sub_rev q p, htdef]
        field_simp
    _ ≤ ENNReal.ofReal α * (ENNReal.ofReal Real.pi * (ENNReal.ofReal ‖q - p‖ * E2 t 0 1)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl (E2_sharp ht)))
end Erdos114H2Proof
namespace Erdos114H3B
open MeasureTheory
open scoped ENNReal
def PairBound : Prop :=
  ∀ (α β : ℝ), 0 ≤ α → 0 ≤ β → ∀ p q : ℂ,
    ENNReal.ofReal (Real.pi * (913 / 500) * (α * β / (α + β)) * ‖p - q‖) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal (α * ‖(z - p)⁻¹‖ + β * ‖(z - q)⁻¹‖ -
        ‖(α : ℂ) * (z - p)⁻¹ + (β : ℂ) * (z - q)⁻¹‖)
def CentralAbs : Prop :=
  ∀ (m : ℕ) (ξ : Fin m → ℂ), ∑ i, ξ i = 0 →
    ENNReal.ofReal (Real.pi * (913 / 1000) * (433 / 500) * ∑ i, ‖ξ i‖) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal ((∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖)
noncomputable section
lemma tangent (x t P : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t) (hP : 0 ≤ P) (h : t ≤ x ^ 2 * P) :
    (3 * (433 / 500) / 2) * t - ((433 / 500) ^ 3 / 2) * P ≤ t * x := by
  rcases le_total x (3 * (433 / 500) / 2) with hc | hc
  · have h1 : x ^ 2 * P * (x - 3 * (433 / 500) / 2) ≤ t * (x - 3 * (433 / 500) / 2) :=
      mul_le_mul_of_nonpos_right h (by linarith)
    have h2 : 0 ≤ P * ((x - 433 / 500) ^ 2 * (x + (433 / 500) / 2)) :=
      mul_nonneg hP (mul_nonneg (sq_nonneg _) (by linarith))
    nlinarith [h1, h2]
  · nlinarith [mul_le_mul_of_nonneg_left hc ht]
lemma tri_le (ri aj ak p q R : ℝ) (_hri : 0 ≤ ri) (haj : 0 ≤ aj) (hak : 0 ≤ ak)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hR' : R ≤ p * q)
    (hc : ri ^ 2 = (aj * p) ^ 2 + (ak * q) ^ 2 + 2 * aj * ak * R) :
    ri ≤ aj * p + ak * q := by
  have hX : 0 ≤ aj * p + ak * q := add_nonneg (mul_nonneg haj hp) (mul_nonneg hak hq)
  have h : ri ^ 2 ≤ (aj * p + ak * q) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hR' (mul_nonneg haj hak)]
  nlinarith [h, _hri, hX]
def pt (T p q D : ℝ) : ℝ := 2 * (T / (2 * p) * (T / (2 * q)) / (T / (2 * p) + T / (2 * q))) * D
lemma pt_nonneg (T p q D : ℝ) (hT : 0 ≤ T) (hp : 0 ≤ p) (hq : 0 ≤ q) (hD : 0 ≤ D) :
    0 ≤ pt T p q D := by
  unfold pt
  have h1 : 0 ≤ T / (2 * p) := div_nonneg hT (by linarith)
  have h2 : 0 ≤ T / (2 * q) := div_nonneg hT (by linarith)
  exact mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg h1 h2) (add_nonneg h1 h2))) hD
lemma pair_real (S ri aj ak p q D R : ℝ) (hS : 0 < S) (hri : 0 ≤ ri) (haj : 0 ≤ aj)
    (hak : 0 ≤ ak) (hp : 0 ≤ p) (hq : 0 ≤ q) (hD : 0 ≤ D)
    (hDsq : D ^ 2 = p ^ 2 + q ^ 2 - 2 * R) (hR : -(p * q) ≤ R) (hR' : R ≤ p * q)
    (hc : ri ^ 2 = (aj * p) ^ 2 + (ak * q) ^ 2 + 2 * aj * ak * R)
    (hSdef : S = ri + aj * p + ak * q) :
    (3 * (433 / 500) / 2) * (aj * p + ak * q - ri)
      - ((433 / 500) ^ 3 / 2) * (4 * (aj * p) * (ak * q)) / S
      ≤ pt (aj * p + ak * q - ri) p q D := by
  have hT0 : 0 ≤ aj * p + ak * q - ri := by
    have := tri_le ri aj ak p q R hri haj hak hp hq hR' hc
    linarith
  have hQ : 0 ≤ ((433 / 500 : ℝ) ^ 3 / 2) * (4 * (aj * p) * (ak * q)) / S :=
    div_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg haj hp)) (mul_nonneg hak hq))) hS.le
  rcases hT0.eq_or_lt with h0 | hpos
  · have hz : pt (aj * p + ak * q - ri) p q D = 0 := by rw [← h0]; simp [pt]
    rw [hz, ← h0]
    linarith
  · have hlow : (aj * p - ak * q) ^ 2 ≤ ri ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hR (mul_nonneg haj hak)]
    have h1 : ak * q - aj * p ≤ ri := by nlinarith [hlow, hri]
    have h2 : aj * p - ak * q ≤ ri := by nlinarith [hlow, hri]
    have hrj : 0 < aj * p := by linarith
    have hrk : 0 < ak * q := by linarith
    have hp0 : 0 < p := by
      rcases hp.eq_or_lt with h | h
      · rw [← h] at hrj; simp at hrj
      · exact h
    have hq0 : 0 < q := by
      rcases hq.eq_or_lt with h | h
      · rw [← h] at hrk; simp at hrk
      · exact h
    have hpq : 0 < p + q := by linarith
    have hTne : aj * p + ak * q - ri ≠ 0 := hpos.ne'
    have hpne : p ≠ 0 := hp0.ne'
    have hqne : q ≠ 0 := hq0.ne'
    have hpqne : p + q ≠ 0 := hpq.ne'
    have hx : pt (aj * p + ak * q - ri) p q D = (aj * p + ak * q - ri) * (D / (p + q)) := by
      unfold pt
      field_simp
      ring
    rw [hx]
    subst hSdef
    have e : D ^ 2 * (4 * (aj * p) * (ak * q))
        - (aj * p + ak * q - ri) * (ri + aj * p + ak * q) * (p + q) ^ 2
        = 2 * aj * ak * (p - q) ^ 2 * (p * q + R) := by
      linear_combination (4 * aj * ak * p * q) * hDsq + (p + q) ^ 2 * hc
    have e2 : 0 ≤ 2 * aj * ak * (p - q) ^ 2 * (p * q + R) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) haj) hak) (sq_nonneg _))
        (by linarith)
    have hxn : 0 ≤ D / (p + q) := div_nonneg hD hpq.le
    have hyp : (aj * p + ak * q - ri) * (ri + aj * p + ak * q)
        ≤ (D / (p + q)) ^ 2 * (4 * (aj * p) * (ak * q)) := by
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have ht := tangent (D / (p + q)) ((aj * p + ak * q - ri) * (ri + aj * p + ak * q))
      (4 * (aj * p) * (ak * q)) hxn (mul_nonneg hT0 hS.le)
      (by positivity) hyp
    have hdiv : (3 * (433 / 500) / 2 * (aj * p + ak * q - ri)
        - (aj * p + ak * q - ri) * (D / (p + q))) * (ri + aj * p + ak * q)
        ≤ (433 / 500) ^ 3 / 2 * (4 * (aj * p) * (ak * q)) := by
      linarith
    have := (le_div_iff₀ hS).mpr hdiv
    linarith
lemma three_real (a1 a2 a3 p1 p2 p3 D12 D13 D23 R12 R13 R23 : ℝ)
    (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3)
    (hd12 : 0 ≤ D12) (hd13 : 0 ≤ D13) (hd23 : 0 ≤ D23)
    (hD12 : D12 ^ 2 = p1 ^ 2 + p2 ^ 2 - 2 * R12)
    (hD13 : D13 ^ 2 = p1 ^ 2 + p3 ^ 2 - 2 * R13)
    (hD23 : D23 ^ 2 = p2 ^ 2 + p3 ^ 2 - 2 * R23)
    (hR12 : -(p1 * p2) ≤ R12) (hR12' : R12 ≤ p1 * p2)
    (hR13 : -(p1 * p3) ≤ R13) (hR13' : R13 ≤ p1 * p3)
    (hR23 : -(p2 * p3) ≤ R23) (hR23' : R23 ≤ p2 * p3)
    (hc3 : (a3 * p3) ^ 2 = (a1 * p1) ^ 2 + (a2 * p2) ^ 2 + 2 * a1 * a2 * R12)
    (hc2 : (a2 * p2) ^ 2 = (a1 * p1) ^ 2 + (a3 * p3) ^ 2 + 2 * a1 * a3 * R13)
    (hc1 : (a1 * p1) ^ 2 = (a2 * p2) ^ 2 + (a3 * p3) ^ 2 + 2 * a2 * a3 * R23) :
    (433 / 500) * (a1 * p1 + a2 * p2 + a3 * p3) ≤
      pt (a1 * p1 + a2 * p2 - a3 * p3) p1 p2 D12
      + pt (a1 * p1 + a3 * p3 - a2 * p2) p1 p3 D13
      + pt (a2 * p2 + a3 * p3 - a1 * p1) p2 p3 D23 := by
  have r1 : 0 ≤ a1 * p1 := mul_nonneg h1 hp1
  have r2 : 0 ≤ a2 * p2 := mul_nonneg h2 hp2
  have r3 : 0 ≤ a3 * p3 := mul_nonneg h3 hp3
  have t3 := tri_le (a3 * p3) a1 a2 p1 p2 R12 r3 h1 h2 hp1 hp2 hR12' hc3
  have t2 := tri_le (a2 * p2) a1 a3 p1 p3 R13 r2 h1 h3 hp1 hp3 hR13' hc2
  have t1 := tri_le (a1 * p1) a2 a3 p2 p3 R23 r1 h2 h3 hp2 hp3 hR23' hc1
  have n3 := pt_nonneg (a1 * p1 + a2 * p2 - a3 * p3) p1 p2 D12 (by linarith) hp1 hp2 hd12
  have n2 := pt_nonneg (a1 * p1 + a3 * p3 - a2 * p2) p1 p3 D13 (by linarith) hp1 hp3 hd13
  have n1 := pt_nonneg (a2 * p2 + a3 * p3 - a1 * p1) p2 p3 D23 (by linarith) hp2 hp3 hd23
  rcases (add_nonneg (add_nonneg r1 r2) r3).eq_or_lt with hS | hS
  · rw [← hS]; linarith
  · have P3 := pair_real (a1 * p1 + a2 * p2 + a3 * p3) (a3 * p3) a1 a2 p1 p2 D12 R12 hS r3
      h1 h2 hp1 hp2 hd12 hD12 hR12 hR12' hc3 (by ring)
    have P2 := pair_real (a1 * p1 + a2 * p2 + a3 * p3) (a2 * p2) a1 a3 p1 p3 D13 R13 hS r2
      h1 h3 hp1 hp3 hd13 hD13 hR13 hR13' hc2 (by ring)
    have P1 := pair_real (a1 * p1 + a2 * p2 + a3 * p3) (a1 * p1) a2 a3 p2 p3 D23 R23 hS r1
      h2 h3 hp2 hp3 hd23 hD23 hR23 hR23' hc1 (by ring)
    have hσ : ((433 / 500 : ℝ) ^ 3 / 2) * (4 * (a1 * p1) * (a2 * p2)) / (a1 * p1 + a2 * p2 + a3 * p3)
        + ((433 / 500 : ℝ) ^ 3 / 2) * (4 * (a1 * p1) * (a3 * p3)) / (a1 * p1 + a2 * p2 + a3 * p3)
        + ((433 / 500 : ℝ) ^ 3 / 2) * (4 * (a2 * p2) * (a3 * p3)) / (a1 * p1 + a2 * p2 + a3 * p3)
        ≤ (433 / 500) / 2 * (a1 * p1 + a2 * p2 + a3 * p3) := by
      rw [← add_div, ← add_div, div_le_iff₀ hS]
      nlinarith [sq_nonneg (a1 * p1 - a2 * p2), sq_nonneg (a1 * p1 - a3 * p3),
        sq_nonneg (a2 * p2 - a3 * p3), mul_nonneg r1 r2, mul_nonneg r1 r3, mul_nonneg r2 r3]
    linarith
lemma cos_rule (u v w : ℂ) (h : u + v + w = 0) :
    Complex.normSq w = Complex.normSq u + Complex.normSq v + 2 * (u * (starRingEnd ℂ) v).re := by
  have hw : w = -(u + v) := by linear_combination h
  rw [hw, Complex.normSq_neg, Complex.normSq_add]
lemma scaled_re (a b : ℝ) (z1 z2 : ℂ) :
    ((a : ℂ) * z1 * (starRingEnd ℂ) ((b : ℂ) * z2)).re = a * b * (z1 * (starRingEnd ℂ) z2).re := by
  rw [map_mul, Complex.conj_ofReal]
  rw [show (a : ℂ) * z1 * ((b : ℂ) * (starRingEnd ℂ) z2)
      = ((a * b : ℝ) : ℂ) * (z1 * (starRingEnd ℂ) z2) by push_cast; ring, Complex.re_ofReal_mul]
lemma cos_real (a1 a2 a3 : ℝ) (z1 z2 z3 : ℂ)
    (h : (a1 : ℂ) * z1 + (a2 : ℂ) * z2 + (a3 : ℂ) * z3 = 0) :
    (a3 * ‖z3‖) ^ 2 = (a1 * ‖z1‖) ^ 2 + (a2 * ‖z2‖) ^ 2
      + 2 * a1 * a2 * (z1 * (starRingEnd ℂ) z2).re := by
  have := cos_rule _ _ _ h
  rw [scaled_re, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul,
    Complex.normSq_ofReal, Complex.normSq_ofReal, Complex.normSq_ofReal,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at this
  linear_combination this
lemma re_bound (z1 z2 : ℂ) :
    -(‖z1‖ * ‖z2‖) ≤ (z1 * (starRingEnd ℂ) z2).re ∧ (z1 * (starRingEnd ℂ) z2).re ≤ ‖z1‖ * ‖z2‖ := by
  have h := Complex.abs_re_le_norm (z1 * (starRingEnd ℂ) z2)
  rw [norm_mul, Complex.norm_conj] at h
  exact abs_le.mp h
lemma dist_sq (z1 z2 : ℂ) :
    ‖z1 - z2‖ ^ 2 = ‖z1‖ ^ 2 + ‖z2‖ ^ 2 - 2 * (z1 * (starRingEnd ℂ) z2).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  exact Complex.normSq_sub z1 z2
def linR {m : ℕ} (w f : Fin m → ℝ) : ℝ := ∑ j, w j * f j
def linC {m : ℕ} (w : Fin m → ℝ) (g : Fin m → ℂ) : ℂ := ∑ j, (w j : ℂ) * g j
def Fw {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) (z : ℂ) : ℝ :=
  linR w (fun j => ‖(z - ξ j)⁻¹‖) - ‖linC w (fun j => (z - ξ j)⁻¹)‖
def Ww {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) : ℝ≥0∞ :=
  ∫⁻ z : ℂ, ENNReal.ofReal (Fw ξ w z)
def Kc : ℝ := Real.pi * (913 / 1000) * (433 / 500)
def Claim {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) : Prop :=
  ENNReal.ofReal (Kc * linR w (fun j => ‖ξ j‖)) ≤ Ww ξ w
def supp {m : ℕ} (w : Fin m → ℝ) : Finset (Fin m) := Finset.univ.filter (fun j => w j ≠ 0)
variable {m : ℕ}
lemma mem_supp {w : Fin m → ℝ} {j : Fin m} : j ∈ supp w ↔ w j ≠ 0 := by
  simp [supp]
lemma linR_comb (a b f : Fin m → ℝ) (l μ : ℝ) :
    linR (fun j => l * a j + μ * b j) f = l * linR a f + μ * linR b f := by
  simp only [linR, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring
lemma linC_comb (a b : Fin m → ℝ) (g : Fin m → ℂ) (l μ : ℝ) :
    linC (fun j => l * a j + μ * b j) g = (l : ℂ) * linC a g + (μ : ℂ) * linC b g := by
  simp only [linC, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by push_cast; ring
lemma linR_add (a b f : Fin m → ℝ) : linR (a + b) f = linR a f + linR b f := by
  simp only [linR, Pi.add_apply, add_mul, Finset.sum_add_distrib]
lemma linC_add (a b : Fin m → ℝ) (g : Fin m → ℂ) : linC (a + b) g = linC a g + linC b g := by
  simp only [linC, Pi.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
lemma linR_single (j : Fin m) (α : ℝ) (f : Fin m → ℝ) : linR (Pi.single j α) f = α * f j := by
  unfold linR
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ j) h
lemma linC_single (j : Fin m) (α : ℝ) (g : Fin m → ℂ) : linC (Pi.single j α) g = α * g j := by
  unfold linC
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ j) h
lemma linC_eq {w w' c : Fin m → ℝ} {ε : ℝ} (h : ∀ j, w' j = w j + ε * c j) (g : Fin m → ℂ) :
    linC w' g = linC w g + (ε : ℂ) * linC c g := by
  simp only [linC, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [h j]; push_cast; ring
lemma linR_nonneg {w f : Fin m → ℝ} (hw : ∀ j, 0 ≤ w j) (hf : ∀ j, 0 ≤ f j) : 0 ≤ linR w f :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hf j)
lemma norm_linC_le {w : Fin m → ℝ} (hw : ∀ j, 0 ≤ w j) (g : Fin m → ℂ) :
    ‖linC w g‖ ≤ linR w (fun j => ‖g j‖) := by
  unfold linC linR
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw j)]
lemma Fw_nonneg (ξ : Fin m → ℂ) {w : Fin m → ℝ} (hw : ∀ j, 0 ≤ w j) (z : ℂ) :
    0 ≤ Fw ξ w z :=
  sub_nonneg.2 (norm_linC_le hw _)
lemma Fw_concave (ξ : Fin m → ℂ) {l μ : ℝ} (hl : 0 ≤ l) (hμ : 0 ≤ μ) (a b : Fin m → ℝ) (z : ℂ) :
    l * Fw ξ a z + μ * Fw ξ b z ≤ Fw ξ (fun j => l * a j + μ * b j) z := by
  unfold Fw
  rw [linR_comb, linC_comb]
  have h1 : ‖(l : ℂ) * linC a (fun j => (z - ξ j)⁻¹) + (μ : ℂ) * linC b (fun j => (z - ξ j)⁻¹)‖
      ≤ l * ‖linC a (fun j => (z - ξ j)⁻¹)‖ + μ * ‖linC b (fun j => (z - ξ j)⁻¹)‖ := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hl,
      Real.norm_of_nonneg hμ]
  linarith
lemma Ww_concave (ξ : Fin m → ℂ) {l μ : ℝ} (hl : 0 ≤ l) (hμ : 0 ≤ μ) {a b w : Fin m → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (hw : ∀ j, w j = l * a j + μ * b j) :
    ENNReal.ofReal l * Ww ξ a + ENNReal.ofReal μ * Ww ξ b ≤ Ww ξ w := by
  have hw' : w = fun j => l * a j + μ * b j := funext hw
  subst hw'
  unfold Ww
  calc ENNReal.ofReal l * (∫⁻ z, ENNReal.ofReal (Fw ξ a z))
        + ENNReal.ofReal μ * (∫⁻ z, ENNReal.ofReal (Fw ξ b z))
      ≤ (∫⁻ z, ENNReal.ofReal l * ENNReal.ofReal (Fw ξ a z))
        + ∫⁻ z, ENNReal.ofReal μ * ENNReal.ofReal (Fw ξ b z) :=
        add_le_add (lintegral_const_mul_le _ _) (lintegral_const_mul_le _ _)
    _ ≤ ∫⁻ z, (ENNReal.ofReal l * ENNReal.ofReal (Fw ξ a z)
        + ENNReal.ofReal μ * ENNReal.ofReal (Fw ξ b z)) := le_lintegral_add _ _
    _ ≤ _ := by
      refine lintegral_mono fun z => ?_
      rw [← ENNReal.ofReal_mul hl, ← ENNReal.ofReal_mul hμ,
        ← ENNReal.ofReal_add (mul_nonneg hl (Fw_nonneg ξ ha z)) (mul_nonneg hμ (Fw_nonneg ξ hb z))]
      exact ENNReal.ofReal_le_ofReal (Fw_concave ξ hl hμ a b z)
lemma Ww_superadd (ξ : Fin m → ℂ) {a b : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) :
    Ww ξ a + Ww ξ b ≤ Ww ξ (a + b) := by
  have h := Ww_concave ξ zero_le_one zero_le_one ha hb (w := a + b)
    (fun j => by simp)
  simpa using h
lemma nn_add {a b : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) : ∀ j, 0 ≤ (a + b) j :=
  fun j => by simp only [Pi.add_apply]; exact add_nonneg (ha j) (hb j)
lemma single_nn (i : Fin m) {α : ℝ} (h : 0 ≤ α) : ∀ j, 0 ≤ (Pi.single i α : Fin m → ℝ) j := by
  intro j
  by_cases hj : j = i
  · subst hj; simp [h]
  · simp [hj]
lemma Ww_pair (ξ : Fin m → ℂ) (j k : Fin m) (α β : ℝ) :
    Ww ξ (Pi.single j α + Pi.single k β) = ∫⁻ z : ℂ, ENNReal.ofReal (α * ‖(z - ξ j)⁻¹‖
      + β * ‖(z - ξ k)⁻¹‖ - ‖(α : ℂ) * (z - ξ j)⁻¹ + (β : ℂ) * (z - ξ k)⁻¹‖) := by
  unfold Ww Fw
  simp only [linR_add, linC_add, linR_single, linC_single]
lemma pairle (hp : PairBound) (ξ : Fin m → ℂ) (j k : Fin m) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ENNReal.ofReal (Real.pi * (913 / 500) * (α * β / (α + β)) * ‖ξ j - ξ k‖)
      ≤ Ww ξ (Pi.single j α + Pi.single k β) :=
  (hp α β hα hβ (ξ j) (ξ k)).trans (Ww_pair ξ j k α β).ge
lemma X_nonneg (D : ℝ) (hD : 0 ≤ D) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    0 ≤ Real.pi * (913 / 500) * (α * β / (α + β)) * D :=
  mul_nonneg (mul_nonneg (by positivity) (div_nonneg (mul_nonneg hα hβ) (add_nonneg hα hβ))) hD
lemma three_measure (hp : PairBound) (ξ : Fin m → ℂ) (i1 i2 i3 : Fin m) (a1 a2 a3 : ℝ)
    (α12 β12 α13 β13 α23 β23 : ℝ) (h12 : 0 ≤ α12) (k12 : 0 ≤ β12) (h13 : 0 ≤ α13)
    (k13 : 0 ≤ β13) (h23 : 0 ≤ α23) (k23 : 0 ≤ β23)
    (hm1 : α12 + α13 ≤ a1) (hm2 : β12 + α23 ≤ a2) (hm3 : β13 + β23 ≤ a3) :
    ENNReal.ofReal (Real.pi * (913 / 500) * (α12 * β12 / (α12 + β12)) * ‖ξ i1 - ξ i2‖
      + Real.pi * (913 / 500) * (α13 * β13 / (α13 + β13)) * ‖ξ i1 - ξ i3‖
      + Real.pi * (913 / 500) * (α23 * β23 / (α23 + β23)) * ‖ξ i2 - ξ i3‖)
      ≤ Ww ξ (Pi.single i1 a1 + Pi.single i2 a2 + Pi.single i3 a3) := by
  have hw : (Pi.single i1 a1 + Pi.single i2 a2 + Pi.single i3 a3 : Fin m → ℝ) =
      (((Pi.single i1 α12 + Pi.single i2 β12) + (Pi.single i1 α13 + Pi.single i3 β13))
        + (Pi.single i2 α23 + Pi.single i3 β23))
      + (Pi.single i1 (a1 - (α12 + α13)) + Pi.single i2 (a2 - (β12 + α23))
        + Pi.single i3 (a3 - (β13 + β23))) := by
    simp only [Pi.single_sub, Pi.single_add]
    abel
  rw [hw, ENNReal.ofReal_add (add_nonneg (X_nonneg _ (norm_nonneg _) h12 k12)
      (X_nonneg _ (norm_nonneg _) h13 k13)) (X_nonneg _ (norm_nonneg _) h23 k23),
    ENNReal.ofReal_add (X_nonneg _ (norm_nonneg _) h12 k12) (X_nonneg _ (norm_nonneg _) h13 k13)]
  have n12 := nn_add (single_nn (m := m) i1 h12) (single_nn i2 k12)
  have n13 := nn_add (single_nn (m := m) i1 h13) (single_nn i3 k13)
  have n23 := nn_add (single_nn (m := m) i2 h23) (single_nn i3 k23)
  have nd := nn_add (nn_add (single_nn (m := m) i1 (show 0 ≤ a1 - (α12 + α13) by linarith))
    (single_nn i2 (show 0 ≤ a2 - (β12 + α23) by linarith)))
    (single_nn i3 (show 0 ≤ a3 - (β13 + β23) by linarith))
  refine le_trans ?_ (Ww_superadd ξ (nn_add (nn_add n12 n13) n23) nd)
  refine le_trans ?_ le_self_add
  refine le_trans ?_ (Ww_superadd ξ (nn_add n12 n13) n23)
  refine le_trans ?_ (add_le_add (Ww_superadd ξ n12 n13) le_rfl)
  exact add_le_add (add_le_add (pairle hp ξ i1 i2 h12 k12) (pairle hp ξ i1 i3 h13 k13))
    (pairle hp ξ i2 i3 h23 k23)
lemma mass_le (a p T T' : ℝ) (ha : 0 ≤ a) (hp : 0 ≤ p) (h : T + T' = 2 * a * p) :
    T / (2 * p) + T' / (2 * p) ≤ a := by
  rcases hp.eq_or_lt with h0 | h0
  · rw [← h0]; simp [ha]
  · rw [← add_div, div_le_iff₀ (by positivity)]
    linarith
lemma three_claim (hp : PairBound) (ξ : Fin m → ℂ) (i1 i2 i3 : Fin m) (a1 a2 a3 : ℝ)
    (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3)
    (hm : (a1 : ℂ) * ξ i1 + (a2 : ℂ) * ξ i2 + (a3 : ℂ) * ξ i3 = 0) :
    ENNReal.ofReal (Kc * (a1 * ‖ξ i1‖ + a2 * ‖ξ i2‖ + a3 * ‖ξ i3‖))
      ≤ Ww ξ (Pi.single i1 a1 + Pi.single i2 a2 + Pi.single i3 a3) := by
  have hc3 := cos_real a1 a2 a3 (ξ i1) (ξ i2) (ξ i3) hm
  have hc2 := cos_real a1 a3 a2 (ξ i1) (ξ i3) (ξ i2) (by linear_combination hm)
  have hc1 := cos_real a2 a3 a1 (ξ i2) (ξ i3) (ξ i1) (by linear_combination hm)
  obtain ⟨hR12, hR12'⟩ := re_bound (ξ i1) (ξ i2)
  obtain ⟨hR13, hR13'⟩ := re_bound (ξ i1) (ξ i3)
  obtain ⟨hR23, hR23'⟩ := re_bound (ξ i2) (ξ i3)
  have hp1 := norm_nonneg (ξ i1)
  have hp2 := norm_nonneg (ξ i2)
  have hp3 := norm_nonneg (ξ i3)
  have r1 : 0 ≤ a1 * ‖ξ i1‖ := mul_nonneg h1 hp1
  have r2 : 0 ≤ a2 * ‖ξ i2‖ := mul_nonneg h2 hp2
  have r3 : 0 ≤ a3 * ‖ξ i3‖ := mul_nonneg h3 hp3
  have t3 := tri_le _ _ _ _ _ _ r3 h1 h2 hp1 hp2 hR12' hc3
  have t2 := tri_le _ _ _ _ _ _ r2 h1 h3 hp1 hp3 hR13' hc2
  have t1 := tri_le _ _ _ _ _ _ r1 h2 h3 hp2 hp3 hR23' hc1
  have hreal := three_real a1 a2 a3 ‖ξ i1‖ ‖ξ i2‖ ‖ξ i3‖ ‖ξ i1 - ξ i2‖ ‖ξ i1 - ξ i3‖
    ‖ξ i2 - ξ i3‖ _ _ _ h1 h2 h3 hp1 hp2 hp3 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (dist_sq _ _) (dist_sq _ _) (dist_sq _ _) hR12 hR12' hR13 hR13' hR23 hR23' hc3 hc2 hc1
  have T3 : 0 ≤ a1 * ‖ξ i1‖ + a2 * ‖ξ i2‖ - a3 * ‖ξ i3‖ := by linarith
  have T2 : 0 ≤ a1 * ‖ξ i1‖ + a3 * ‖ξ i3‖ - a2 * ‖ξ i2‖ := by linarith
  have T1 : 0 ≤ a2 * ‖ξ i2‖ + a3 * ‖ξ i3‖ - a1 * ‖ξ i1‖ := by linarith
  have key := three_measure hp ξ i1 i2 i3 a1 a2 a3
    ((a1 * ‖ξ i1‖ + a2 * ‖ξ i2‖ - a3 * ‖ξ i3‖) / (2 * ‖ξ i1‖))
    ((a1 * ‖ξ i1‖ + a2 * ‖ξ i2‖ - a3 * ‖ξ i3‖) / (2 * ‖ξ i2‖))
    ((a1 * ‖ξ i1‖ + a3 * ‖ξ i3‖ - a2 * ‖ξ i2‖) / (2 * ‖ξ i1‖))
    ((a1 * ‖ξ i1‖ + a3 * ‖ξ i3‖ - a2 * ‖ξ i2‖) / (2 * ‖ξ i3‖))
    ((a2 * ‖ξ i2‖ + a3 * ‖ξ i3‖ - a1 * ‖ξ i1‖) / (2 * ‖ξ i2‖))
    ((a2 * ‖ξ i2‖ + a3 * ‖ξ i3‖ - a1 * ‖ξ i1‖) / (2 * ‖ξ i3‖))
    (div_nonneg T3 (by linarith)) (div_nonneg T3 (by linarith))
    (div_nonneg T2 (by linarith)) (div_nonneg T2 (by linarith))
    (div_nonneg T1 (by linarith)) (div_nonneg T1 (by linarith))
    (mass_le _ _ _ _ h1 hp1 (by ring)) (mass_le _ _ _ _ h2 hp2 (by ring))
    (mass_le _ _ _ _ h3 hp3 (by ring))
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) key
  unfold pt at hreal
  have hpi : 0 ≤ Real.pi * (913 / 1000) := by positivity
  have := mul_le_mul_of_nonneg_left hreal hpi
  unfold Kc
  linarith
lemma claim_of_rep (hp : PairBound) (ξ : Fin m → ℂ) (w : Fin m → ℝ) (x y z : Fin m)
    (b1 b2 b3 : ℝ) (h1 : 0 ≤ b1) (h2 : 0 ≤ b2) (h3 : 0 ≤ b3)
    (hrep : w = Pi.single x b1 + Pi.single y b2 + Pi.single z b3) (hm : linC w ξ = 0) :
    Claim ξ w := by
  subst hrep
  rw [linC_add, linC_add, linC_single, linC_single, linC_single] at hm
  unfold Claim
  simp only [linR_add, linR_single]
  exact three_claim hp ξ x y z b1 b2 b3 h1 h2 h3 hm
lemma base (hp : PairBound) (ξ : Fin m → ℂ) (w : Fin m → ℝ) (h3 : (supp w).card ≤ 3)
    (hw : ∀ j, 0 ≤ w j) (hm : linC w ξ = 0) : Claim ξ w := by
  rcases (by omega : (supp w).card = 0 ∨ (supp w).card = 1 ∨ (supp w).card = 2 ∨
      (supp w).card = 3) with h | h | h | h
  · have h0 := Finset.card_eq_zero.mp h
    have hz : ∀ j, w j = 0 := by
      intro j
      by_contra hj
      have := mem_supp.mpr hj
      rw [h0] at this
      simp at this
    have : linR w (fun j => ‖ξ j‖) = 0 := by simp [linR, hz]
    unfold Claim
    rw [this, mul_zero, ENNReal.ofReal_zero]
    exact bot_le
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
    have hs : ∀ j, w j ≠ 0 → j = x := fun j hj => by
      have := mem_supp.mpr hj
      rw [hx] at this
      simpa using this
    refine claim_of_rep hp ξ w x x x (w x) 0 0 (hw x) le_rfl le_rfl ?_ hm
    funext j
    simp only [Pi.add_apply, Pi.single_apply]
    by_cases hj : j = x
    · subst hj; simp
    · simp only [hj, if_false, add_zero]
      by_contra hne
      exact hj (hs j hne)
  · obtain ⟨x, y, hxy, hs0⟩ := Finset.card_eq_two.mp h
    have hs : ∀ j, w j ≠ 0 → j = x ∨ j = y := fun j hj => by
      have := mem_supp.mpr hj
      rw [hs0] at this
      simpa using this
    refine claim_of_rep hp ξ w x y y (w x) (w y) 0 (hw x) (hw y) le_rfl ?_ hm
    funext j
    simp only [Pi.add_apply, Pi.single_apply]
    by_cases hjx : j = x
    · subst hjx; simp [hxy]
    · by_cases hjy : j = y
      · subst hjy; simp [hjx]
      · simp only [hjx, hjy, if_false, add_zero]
        by_contra hne
        rcases hs j hne with h' | h'
        · exact hjx h'
        · exact hjy h'
  · obtain ⟨x, y, z, hxy, hxz, hyz, hs0⟩ := Finset.card_eq_three.mp h
    have hs : ∀ j, w j ≠ 0 → j = x ∨ j = y ∨ j = z := fun j hj => by
      have := mem_supp.mpr hj
      rw [hs0] at this
      simpa using this
    refine claim_of_rep hp ξ w x y z (w x) (w y) (w z) (hw x) (hw y) (hw z) ?_ hm
    funext j
    simp only [Pi.add_apply, Pi.single_apply]
    by_cases hjx : j = x
    · subst hjx; simp [hxy, hxz]
    · by_cases hjy : j = y
      · subst hjy; simp [hjx, hyz]
      · by_cases hjz : j = z
        · subst hjz; simp [hjx, hjy]
        · simp only [hjx, hjy, hjz, if_false, add_zero]
          by_contra hne
          rcases hs j hne with h' | h' | h'
          · exact hjx h'
          · exact hjy h'
          · exact hjz h'
lemma step (w c : Fin m → ℝ) (hw : ∀ j, 0 ≤ w j) (hsupp : ∀ j, w j = 0 → c j = 0)
    (hneg : ∃ j, c j < 0) :
    ∃ ε > 0, ∃ w' : Fin m → ℝ, (∀ j, w' j = w j + ε * c j) ∧ (∀ j, 0 ≤ w' j) ∧
      (supp w').card < (supp w).card := by
  have hN : (Finset.univ.filter (fun j => c j < 0)).Nonempty := by
    obtain ⟨j, hj⟩ := hneg
    exact ⟨j, by simp [hj]⟩
  obtain ⟨j0, hj0N, hmin⟩ := Finset.exists_min_image _ (fun j => w j / (-c j)) hN
  have hc0 : c j0 < 0 := by simpa using hj0N
  have hw0 : 0 < w j0 := lt_of_le_of_ne (hw j0) (fun h => by
    have := hsupp j0 h.symm
    linarith)
  have hεpos : 0 < w j0 / (-c j0) := div_pos hw0 (by linarith)
  refine ⟨w j0 / (-c j0), hεpos, fun j => w j + w j0 / (-c j0) * c j, fun j => rfl, ?_, ?_⟩
  · intro j
    by_cases hcj : c j < 0
    · have h1 := hmin j (by simp [hcj])
      have h' : w j0 / (-c j0) * (-c j) ≤ w j := (le_div_iff₀ (by linarith)).mp h1
      show 0 ≤ w j + w j0 / (-c j0) * c j
      linarith
    · push Not at hcj
      have := mul_nonneg hεpos.le hcj
      show 0 ≤ w j + w j0 / (-c j0) * c j
      linarith [hw j]
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨j0, mem_supp.mpr hw0.ne', ?_⟩
      rw [mem_supp, not_not]
      have : w j0 / (-c j0) * c j0 = -w j0 := by
        rw [div_mul_eq_mul_div, div_eq_iff (neg_ne_zero.mpr hc0.ne)]
        ring
      show w j0 + w j0 / (-c j0) * c j0 = 0
      linarith
    · intro j hj
      rw [mem_supp] at hj ⊢
      intro h
      apply hj
      show w j + w j0 / (-c j0) * c j = 0
      rw [h, hsupp j h]
      ring
lemma reduce (ξ : Fin m → ℂ) (w c : Fin m → ℝ) (hw : ∀ j, 0 ≤ w j) (hm : linC w ξ = 0)
    (hsupp : ∀ j, w j = 0 → c j = 0) (hcm : linC c ξ = 0) (hneg : ∃ j, c j < 0)
    (hpos : ∃ j, 0 < c j)
    (ih : ∀ w' : Fin m → ℝ, (supp w').card < (supp w).card → (∀ j, 0 ≤ w' j) →
      linC w' ξ = 0 → Claim ξ w') : Claim ξ w := by
  obtain ⟨e1, he1, w1, hw1, hn1, hc1⟩ := step w c hw hsupp hneg
  obtain ⟨e2, he2, w2, hw2, hn2, hc2⟩ := step w (fun j => -c j) hw
    (fun j h => by simp [hsupp j h]) (by obtain ⟨j, hj⟩ := hpos; exact ⟨j, by linarith⟩)
  have hm1 : linC w1 ξ = 0 := by rw [linC_eq hw1, hm, hcm]; simp
  have hcm' : linC (fun j => -c j) ξ = 0 := by
    have : linC (fun j => -c j) ξ = -linC c ξ := by
      simp only [linC, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib]
    rw [this, hcm, neg_zero]
  have hm2 : linC w2 ξ = 0 := by rw [linC_eq hw2, hm, hcm']; simp
  have H1 := ih w1 hc1 hn1 hm1
  have H2 := ih w2 hc2 hn2 hm2
  have hsum : 0 < e1 + e2 := by linarith
  have hl : 0 ≤ e2 / (e1 + e2) := div_nonneg he2.le hsum.le
  have hμ : 0 ≤ e1 / (e1 + e2) := div_nonneg he1.le hsum.le
  have hcomb : ∀ j, w j = e2 / (e1 + e2) * w1 j + e1 / (e1 + e2) * w2 j := by
    intro j
    rw [hw1 j, hw2 j]
    field_simp
    ring
  have hM : linR w (fun j => ‖ξ j‖)
      = e2 / (e1 + e2) * linR w1 (fun j => ‖ξ j‖) + e1 / (e1 + e2) * linR w2 (fun j => ‖ξ j‖) := by
    rw [← linR_comb]
    congr 1
    exact funext hcomb
  have hM1 : 0 ≤ Kc * linR w1 (fun j => ‖ξ j‖) :=
    mul_nonneg (by unfold Kc; positivity) (linR_nonneg hn1 (fun j => norm_nonneg _))
  have hM2 : 0 ≤ Kc * linR w2 (fun j => ‖ξ j‖) :=
    mul_nonneg (by unfold Kc; positivity) (linR_nonneg hn2 (fun j => norm_nonneg _))
  unfold Claim at H1 H2 ⊢
  calc ENNReal.ofReal (Kc * linR w (fun j => ‖ξ j‖))
      = ENNReal.ofReal (e2 / (e1 + e2) * (Kc * linR w1 (fun j => ‖ξ j‖))
          + e1 / (e1 + e2) * (Kc * linR w2 (fun j => ‖ξ j‖))) := by
        rw [hM]; ring_nf
    _ = ENNReal.ofReal (e2 / (e1 + e2)) * ENNReal.ofReal (Kc * linR w1 (fun j => ‖ξ j‖))
          + ENNReal.ofReal (e1 / (e1 + e2)) * ENNReal.ofReal (Kc * linR w2 (fun j => ‖ξ j‖)) := by
        rw [ENNReal.ofReal_add (mul_nonneg hl hM1) (mul_nonneg hμ hM2),
          ENNReal.ofReal_mul hl, ENNReal.ofReal_mul hμ]
    _ ≤ ENNReal.ofReal (e2 / (e1 + e2)) * Ww ξ w1 + ENNReal.ofReal (e1 / (e1 + e2)) * Ww ξ w2 :=
        by gcongr
    _ ≤ Ww ξ w := Ww_concave ξ hl hμ hn1 hn2 hcomb
lemma exists_rel (ξ : Fin m → ℂ) (w : Fin m → ℝ) (h4 : 4 ≤ (supp w).card) :
    ∃ c : Fin m → ℝ, (∀ j, w j = 0 → c j = 0) ∧ linC c ξ = 0 ∧ ∑ j, c j = 0 ∧
      ∃ j, c j ≠ 0 := by
  classical
  by_cases hinj : Set.InjOn ξ (supp w)
  · have ht : ((supp w).image ξ).card = (supp w).card := Finset.card_image_of_injOn hinj
    have hfr : Module.finrank ℝ ℂ + 1 < ((supp w).image ξ).card := by
      rw [Complex.finrank_real_complex, ht]; omega
    obtain ⟨f, hf1, hf2, x, hx, hfx⟩ :=
      Module.exists_nontrivial_relation_sum_zero_of_finrank_succ_lt_card hfr
    refine ⟨fun j => if j ∈ supp w then f (ξ j) else 0, ?_, ?_, ?_, ?_⟩
    · intro j hj
      have : j ∉ supp w := fun h => (mem_supp.mp h) hj
      simp [this]
    · calc linC (fun j => if j ∈ supp w then f (ξ j) else 0) ξ
          = ∑ j ∈ supp w, (f (ξ j) : ℂ) * ξ j := by
            unfold linC
            rw [← Finset.sum_subset (Finset.subset_univ (supp w))]
            · exact Finset.sum_congr rfl (fun j hj => by simp [hj])
            · intro j _ hj
              simp [hj]
        _ = ∑ e ∈ (supp w).image ξ, (f e : ℂ) * e :=
            (Finset.sum_image (f := fun e => (f e : ℂ) * e) hinj).symm
        _ = ∑ e ∈ (supp w).image ξ, f e • e :=
            Finset.sum_congr rfl (fun e _ => Complex.real_smul.symm)
        _ = 0 := hf1
    · calc ∑ j, (if j ∈ supp w then f (ξ j) else 0)
          = ∑ j ∈ supp w, f (ξ j) := by
            rw [← Finset.sum_subset (Finset.subset_univ (supp w))]
            · exact Finset.sum_congr rfl (fun j hj => by simp [hj])
            · intro j _ hj
              simp [hj]
        _ = ∑ e ∈ (supp w).image ξ, f e := (Finset.sum_image hinj).symm
        _ = 0 := hf2
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨j, by simp [hj, hfx]⟩
  · unfold Set.InjOn at hinj
    push Not at hinj
    obtain ⟨a, ha, b, hb, hab, hne⟩ := hinj
    have ha' : w a ≠ 0 := mem_supp.mp ha
    have hb' : w b ≠ 0 := mem_supp.mp hb
    refine ⟨Pi.single a 1 + Pi.single b (-1), ?_, ?_, ?_, ?_⟩
    · intro j hj
      have hja : j ≠ a := fun h => ha' (h ▸ hj)
      have hjb : j ≠ b := fun h => hb' (h ▸ hj)
      simp [hja, hjb]
    · rw [linC_add, linC_single, linC_single, hab]
      push_cast
      ring
    · simp [Finset.sum_add_distrib]
    · exact ⟨a, by simp [hne]⟩
lemma signs (c : Fin m → ℝ) (hs : ∑ j, c j = 0) (hne : ∃ j, c j ≠ 0) :
    (∃ j, c j < 0) ∧ ∃ j, 0 < c j := by
  obtain ⟨j, hj⟩ := hne
  constructor
  · by_contra h
    push Not at h
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h i)).mp hs
    exact hj (this j (Finset.mem_univ j))
  · by_contra h
    push Not at h
    have := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => h i)).mp hs
    exact hj (this j (Finset.mem_univ j))
theorem claim_main (hp : PairBound) (ξ : Fin m → ℂ) :
    ∀ n : ℕ, ∀ w : Fin m → ℝ, (supp w).card ≤ n → (∀ j, 0 ≤ w j) → linC w ξ = 0 →
      Claim ξ w := by
  intro n
  induction n with
  | zero => intro w hc hw hm; exact base hp ξ w (by omega) hw hm
  | succ n ih =>
    intro w hc hw hm
    by_cases h3 : (supp w).card ≤ 3
    · exact base hp ξ w h3 hw hm
    · obtain ⟨c, hcs, hcm, hcsum, hcne⟩ := exists_rel ξ w (by omega)
      obtain ⟨hneg, hpos⟩ := signs c hcsum hcne
      exact reduce ξ w c hw hm hcs hcm hneg hpos
        (fun w' hlt hw' hm' => ih w' (by omega) hw' hm')
end
theorem central_abs (hp : PairBound) : CentralAbs := by
  intro m ξ hsum
  have h := claim_main hp ξ m (fun _ => 1)
    ((Finset.card_le_univ _).trans (by simp)) (fun _ => zero_le_one)
    (by simp [linC, hsum])
  simpa [Claim, Kc, linR, linC, Ww, Fw] using h
end Erdos114H3B
namespace Erdos114Radius
open Complex Polynomial Finset Metric MeasureTheory Real
open scoped ENNReal
noncomputable section
private def weightedRootDefect {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) (z : ℂ) : ℝ :=
  (∑ i, w i * ‖(z - ξ i)⁻¹‖) - ‖∑ i, (w i : ℂ) * (z - ξ i)⁻¹‖
private def weightedRootEnergy {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / Real.pi) * ∫⁻ z : ℂ, ENNReal.ofReal (weightedRootDefect ξ w z)
private def indexWeights {m k : ℕ} (f : Fin k → Fin m) (w : Fin k → ℝ) (j : Fin m) : ℝ :=
  ∑ i, if j = f i then w i else 0
private theorem indexWeights_smul_sum {m k : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : Fin k → Fin m) (w : Fin k → ℝ) (v : Fin m → V) :
    (∑ j, indexWeights f w j • v j) = ∑ i, w i • v (f i) := by
  simp_rw [indexWeights, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp
private theorem weightedRootEnergy_indexWeights {m k : ℕ} (ξ : Fin m → ℂ) (f : Fin k → Fin m)
    (w : Fin k → ℝ) : weightedRootEnergy ξ (indexWeights f w) = weightedRootEnergy (ξ ∘ f) w := by
  unfold weightedRootEnergy
  congr 1
  apply lintegral_congr
  intro z
  apply congrArg ENNReal.ofReal
  have hn := indexWeights_smul_sum f w (fun j => ‖(z - ξ j)⁻¹‖)
  have hc := indexWeights_smul_sum f w (fun j => (z - ξ j)⁻¹)
  simp only [smul_eq_mul, Complex.real_smul] at hn hc
  simp only [weightedRootDefect, hn, hc, Function.comp_apply]
private theorem weightedRootDefect_nonneg {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (z : ℂ) : 0 ≤ weightedRootDefect ξ w z := by
  unfold weightedRootDefect
  have h := norm_sum_le univ (fun i => (w i : ℂ) * (z - ξ i)⁻¹)
  have he : (∑ i, ‖(w i : ℂ) * (z - ξ i)⁻¹‖) = ∑ i, w i * ‖(z - ξ i)⁻¹‖ := by
    apply sum_congr rfl
    intro i _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i)]
  linarith
private theorem weightedRootEnergy_add {m : ℕ} (ξ : Fin m → ℂ) (w₁ w₂ : Fin m → ℝ)
    (hw₁ : ∀ i, 0 ≤ w₁ i) (hw₂ : ∀ i, 0 ≤ w₂ i) :
    weightedRootEnergy ξ w₁ + weightedRootEnergy ξ w₂ ≤
      weightedRootEnergy ξ (fun i => w₁ i + w₂ i) := by
  unfold weightedRootEnergy
  rw [← mul_add, ← lintegral_add_left']
  · gcongr with z
    rw [← ENNReal.ofReal_add (weightedRootDefect_nonneg ξ w₁ hw₁ z)
      (weightedRootDefect_nonneg ξ w₂ hw₂ z)]
    apply ENNReal.ofReal_le_ofReal
    unfold weightedRootDefect
    have htri := norm_add_le (∑ i, (w₁ i : ℂ) * (z - ξ i)⁻¹) (∑ i, (w₂ i : ℂ) * (z - ξ i)⁻¹)
    have h1 : (∑ i, (w₁ i + w₂ i) * ‖(z - ξ i)⁻¹‖) =
        (∑ i, w₁ i * ‖(z - ξ i)⁻¹‖) + (∑ i, w₂ i * ‖(z - ξ i)⁻¹‖) := by
      simp_rw [add_mul, sum_add_distrib]
    have h2 : (∑ i, ((w₁ i + w₂ i : ℝ) : ℂ) * (z - ξ i)⁻¹) =
        (∑ i, (w₁ i : ℂ) * (z - ξ i)⁻¹) + (∑ i, (w₂ i : ℂ) * (z - ξ i)⁻¹) := by
      simp_rw [Complex.ofReal_add, add_mul, sum_add_distrib]
    rw [h1, h2]
    linarith
  · apply Measurable.aemeasurable
    apply ENNReal.measurable_ofReal.comp
    unfold weightedRootDefect
    fun_prop
private theorem weightedRootEnergy_finset_sum {ι : Type*} {m : ℕ} (ξ : Fin m → ℂ)
    (s : Finset ι) (w : ι → Fin m → ℝ) (hw : ∀ j ∈ s, ∀ i, 0 ≤ w j i) :
    (∑ j ∈ s, weightedRootEnergy ξ (w j)) ≤ weightedRootEnergy ξ (fun i => ∑ j ∈ s, w j i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [weightedRootEnergy, weightedRootDefect]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    simp_rw [Finset.sum_insert hj]
    exact (add_le_add (le_refl (weightedRootEnergy ξ (w j)))
      (ih (fun k hk => hw k (Finset.mem_insert_of_mem hk)))).trans (weightedRootEnergy_add ξ _ _
        (hw j (Finset.mem_insert_self _ _))
        (fun i => Finset.sum_nonneg (fun k hk => hw k (Finset.mem_insert_of_mem hk) i)))
private theorem weightedRootEnergy_smul {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ)
    (c : ℝ) (hc : 0 ≤ c) :
    weightedRootEnergy ξ (fun i => c * w i) = ENNReal.ofReal c * weightedRootEnergy ξ w := by
  unfold weightedRootEnergy
  have he : ∀ z : ℂ, ENNReal.ofReal (weightedRootDefect ξ (fun i => c * w i) z) =
      ENNReal.ofReal c * ENNReal.ofReal (weightedRootDefect ξ w z) := by
    intro z
    rw [← ENNReal.ofReal_mul hc]
    congr 1
    unfold weightedRootDefect
    have h1 : (∑ i, c * w i * ‖(z - ξ i)⁻¹‖) = c * ∑ i, w i * ‖(z - ξ i)⁻¹‖ := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    have h2 : (∑ i, ((c * w i : ℝ) : ℂ) * (z - ξ i)⁻¹) = (c : ℂ) * ∑ i, (w i : ℂ) * (z - ξ i)⁻¹ := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by push_cast; ring
    rw [h1, h2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
    ring
  rw [lintegral_congr he, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  ring
private theorem weightedRootEnergy_translate {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ) (a : ℂ) :
    weightedRootEnergy (fun i => ξ i + a) w = weightedRootEnergy ξ w := by
  unfold weightedRootEnergy
  congr 1
  have hmp : MeasurePreserving (fun z : ℂ => z + a) volume volume :=
    MeasureTheory.measurePreserving_add_right volume a
  rw [← hmp.lintegral_comp_emb (Homeomorph.addRight a).measurableEmbedding]
  apply lintegral_congr
  intro z
  congr 1
  unfold weightedRootDefect
  have hsub (i : Fin m) : z + a - (ξ i + a) = z - ξ i := by ring
  simp only [hsub]
private theorem weightedRootEnergy_ones {m : ℕ} (ξ : Fin m → ℂ) :
    weightedRootEnergy ξ (fun _ => 1) =
      ENNReal.ofReal (1 / Real.pi) *
        ∫⁻ z : ℂ, ENNReal.ofReal ((∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖) := by
  unfold weightedRootEnergy weightedRootDefect
  simp
private abbrev PairBoundProp : Prop :=
  ∀ (α β : ℝ), 0 ≤ α → 0 ≤ β → ∀ p q : ℂ,
    ENNReal.ofReal (Real.pi * (913 / 500) * (α * β / (α + β)) * ‖p - q‖) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal (α * ‖(z - p)⁻¹‖ + β * ‖(z - q)⁻¹‖ -
        ‖(α : ℂ) * (z - p)⁻¹ + (β : ℂ) * (z - q)⁻¹‖)
private abbrev CentralAbsProp : Prop :=
  ∀ (m : ℕ) (ξ : Fin m → ℂ), ∑ i, ξ i = 0 →
    ENNReal.ofReal (Real.pi * (913 / 1000) * (433 / 500) * ∑ i, ‖ξ i‖) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal ((∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖)
private abbrev OrderedExcessProp : Prop :=
  ∀ m : ℕ, 5 ≤ m → ∀ ξ : Fin m → ℂ, ∑ i, ξ i = 0 →
    ∀ A : ℝ, 0 < A →
      ENNReal.ofReal (1 / Real.pi) *
        ∫⁻ z : ℂ, ENNReal.ofReal ((∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖) ≤
        ENNReal.ofReal (913 / 500 * A) →
      (∑ i, max (‖ξ i‖ - (1000 / 433 * A + A) / ((m : ℝ) - 1)) 0) ≤
        A - (1000 / 433 * A + A) / ((m : ℝ) - 1)
private theorem pair_weightedRootEnergy (hpair : PairBoundProp) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (p q : ℂ) :
    ENNReal.ofReal ((913 / 500) * (a * b / (a + b)) * ‖p - q‖) ≤
      weightedRootEnergy ![p, q] ![a, b] := by
  have hp := hpair a b ha hb p q
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmul := mul_le_mul' (le_refl (ENNReal.ofReal (1 / Real.pi))) hp
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / Real.pi)] at hmul
  have hsimp : (1 / Real.pi) * (Real.pi * (913 / 500) * (a * b / (a + b)) * ‖p - q‖) =
      (913 / 500) * (a * b / (a + b)) * ‖p - q‖ := by
    field_simp [hpi.ne']
  rw [hsimp] at hmul
  refine hmul.trans_eq ?_
  unfold weightedRootEnergy
  congr 1
  apply lintegral_congr
  intro z
  unfold weightedRootDefect
  simp [Fin.sum_univ_two]
private theorem centered_root_sharp_radius (hpair : PairBoundProp) {m : ℕ} (hm : 2 ≤ m)
    (ξ : Fin m → ℂ) (hc : ∑ j, ξ j = 0) (i : Fin m) :
    ENNReal.ofReal ((913 / 500) * ‖ξ i‖) ≤ weightedRootEnergy ξ (fun _ => 1) := by
  classical
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hm_pos : (0 : ℝ) < m := by positivity
  let a : ℝ := 1 / ((m : ℝ) - 1)
  have ha : 0 < a := div_pos one_pos hm1_pos
  let f (j : Fin m) : Fin 2 → Fin m := ![i, j]
  let w : Fin 2 → ℝ := ![a, 1]
  let v (j : Fin m) : Fin m → ℝ := indexWeights (f j) w
  have hv (j : Fin m) (k : Fin m) : 0 ≤ v j k := by
    apply sum_nonneg
    intro r _
    split_ifs <;> fin_cases r <;> simp [w, ha.le]
  let s : Finset (Fin m) := univ.erase i
  have hscard : s.card = m - 1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  have hsum_v (k : Fin m) : (∑ j ∈ s, v j k) = 1 := by
    by_cases hki : k = i
    · subst k
      have hterm (j : Fin m) (hj : j ∈ s) : v j i = a := by
        have hji : i ≠ j := (mem_erase.mp hj).1.symm
        simp [v, f, w, indexWeights, Fin.sum_univ_two, hji]
      rw [sum_congr rfl hterm, sum_const, hscard, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ m),
        Nat.cast_one]
      dsimp [a]
      field_simp [hm1_pos.ne']
    · have hks : k ∈ s := mem_erase.mpr ⟨hki, mem_univ k⟩
      rw [sum_eq_single k]
      · simp [v, f, w, indexWeights, Fin.sum_univ_two, hki]
      · intro j hj hjk
        simp [v, f, w, indexWeights, Fin.sum_univ_two, hki, hjk.symm]
      · intro hnk; exact absurd hks hnk
  have hwhole : (∑ j ∈ s, weightedRootEnergy ξ (v j)) ≤ weightedRootEnergy ξ (fun _ => 1) := by
    have h := weightedRootEnergy_finset_sum ξ s v (fun j _ k => hv j k)
    simpa only [show (fun k => ∑ j ∈ s, v j k) = (fun _ => 1) from funext hsum_v] using h
  have hcoef : a * 1 / (a + 1) = 1 / (m : ℝ) := by
    dsimp [a]
    field_simp [hm1_pos.ne', hm_pos.ne'] <;> ring
  have hpair_j (j : Fin m) :
      ENNReal.ofReal ((913 / 500) * (1 / (m : ℝ)) * ‖ξ i - ξ j‖) ≤ weightedRootEnergy ξ (v j) := by
    have hp := pair_weightedRootEnergy hpair a 1 ha.le zero_le_one (ξ i) (ξ j)
    rw [hcoef] at hp
    have hf : ξ ∘ f j = ![ξ i, ξ j] := by funext r; fin_cases r <;> rfl
    simpa only [v, weightedRootEnergy_indexWeights, hf, w] using hp
  have hsum_dist : (m : ℝ) * ‖ξ i‖ ≤ ∑ j ∈ s, ‖ξ i - ξ j‖ := by
    have hid : (∑ j ∈ s, (ξ i - ξ j)) = (m : ℂ) * ξ i := by
      have h1 : (∑ j ∈ s, ξ j) = -ξ i := by
        have := add_sum_erase univ ξ (mem_univ i)
        rw [hc] at this
        exact eq_neg_of_add_eq_zero_right this
      rw [sum_sub_distrib, sum_const, hscard, nsmul_eq_mul, h1, Nat.cast_sub (by omega : 1 ≤ m),
        Nat.cast_one]
      ring
    have htri := norm_sum_le s (fun j => ξ i - ξ j)
    rw [hid, norm_mul, Complex.norm_natCast] at htri
    exact htri
  have hlow : ENNReal.ofReal ((913 / 500) * ‖ξ i‖) ≤
      ∑ j ∈ s, ENNReal.ofReal ((913 / 500) * (1 / (m : ℝ)) * ‖ξ i - ξ j‖) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity), ← mul_sum]
    apply ENNReal.ofReal_le_ofReal
    have hmul := mul_le_mul_of_nonneg_left hsum_dist (by positivity : 0 ≤ (913 / 500 : ℝ) * (1 / (m : ℝ)))
    have hsimp : (913 / 500 : ℝ) * (1 / (m : ℝ)) * ((m : ℝ) * ‖ξ i‖) = (913 / 500 : ℝ) * ‖ξ i‖ := by
      field_simp [hm_pos.ne']
    linarith
  exact hlow.trans ((sum_le_sum fun j _ => hpair_j j).trans hwhole)
private theorem peeled_pair_budget (hpair : PairBoundProp) {m : ℕ} (hm : 0 < m)
    (ξ : Fin (m + 1) → ℂ) (i : Fin (m + 1)) (b : ℝ) (hb : 0 ≤ b) (hb₁ : b ≤ 1) :
    ENNReal.ofReal ((913 / 500) * (b / (1 + (m : ℝ) * b)) * ∑ j : Fin m, ‖ξ i - ξ (i.succAbove j)‖) +
      ENNReal.ofReal (1 - b) * weightedRootEnergy (fun j => ξ (i.succAbove j)) (fun _ => 1) ≤
      weightedRootEnergy ξ (fun _ => 1) := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let a : ℝ := 1 / (m : ℝ)
  have ha : 0 < a := by positivity
  let f (j : Fin m) : Fin 2 → Fin (m + 1) := ![i, i.succAbove j]
  let w : Fin 2 → ℝ := ![a, b]
  let v (j : Fin m) : Fin (m + 1) → ℝ := indexWeights (f j) w
  let rest : Fin (m + 1) → ℝ := indexWeights i.succAbove (fun _ => 1 - b)
  have hv (j : Fin m) (k : Fin (m + 1)) : 0 ≤ v j k := by
    apply sum_nonneg
    intro r _
    split_ifs <;> fin_cases r <;> simp [w, ha.le, hb]
  have hrest (k : Fin (m + 1)) : 0 ≤ rest k := by
    apply sum_nonneg
    intro r _
    split_ifs <;> linarith
  have hsum (k : Fin (m + 1)) : (∑ j, v j k) + rest k = 1 := by
    induction k using Fin.succAboveCases i with
    | x =>
      simpa [v, f, w, rest, indexWeights, Fin.sum_univ_two, Fin.ne_succAbove, a, hm'.ne']
    | p j =>
      simp [v, f, w, rest, indexWeights, Fin.sum_univ_two, Fin.succAbove_ne, Fin.succAbove_right_inj]
  have hcomb : (fun k => (∑ j, v j k) + rest k) = fun _ => 1 := funext hsum
  have hwhole := weightedRootEnergy_add ξ (fun k => ∑ j, v j k) rest
    (fun k => sum_nonneg (fun j _ => hv j k)) hrest
  rw [hcomb] at hwhole
  have hpieces := weightedRootEnergy_finset_sum ξ univ v (fun j _ k => hv j k)
  have hres : weightedRootEnergy ξ rest =
      ENNReal.ofReal (1 - b) * weightedRootEnergy (fun j => ξ (i.succAbove j)) (fun _ => 1) := by
    rw [show rest = indexWeights i.succAbove (fun _ => (1 - b) * 1) by simp [rest],
      weightedRootEnergy_indexWeights, weightedRootEnergy_smul _ _ _ (sub_nonneg.mpr hb₁)]
    rfl
  let c := (913 / 500 : ℝ) * (b / (1 + (m : ℝ) * b))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hpair_j (j : Fin m) :
      ENNReal.ofReal (c * ‖ξ i - ξ (i.succAbove j)‖) ≤ weightedRootEnergy ξ (v j) := by
    have hp := pair_weightedRootEnergy hpair a b ha.le hb (ξ i) (ξ (i.succAbove j))
    have hcoef : a * b / (a + b) = b / (1 + (m : ℝ) * b) := by
      dsimp only [a]
      field_simp [hm'.ne', (add_pos_of_pos_of_nonneg ha hb).ne',
        (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (mul_nonneg hm'.le hb)).ne'] <;> ring
    rw [hcoef] at hp
    have hf : ξ ∘ f j = ![ξ i, ξ (i.succAbove j)] := by funext k; fin_cases k <;> rfl
    simpa only [v, weightedRootEnergy_indexWeights, hf, w, c] using hp
  rw [← hres]
  apply le_trans _ ((add_le_add hpieces (le_refl (weightedRootEnergy ξ rest))).trans hwhole)
  apply add_le_add _ (le_refl (weightedRootEnergy ξ rest))
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg hc (norm_nonneg _))]
  exact sum_le_sum (fun j _ => hpair_j j)
private theorem centered_peeled_root_energy (hpair : PairBoundProp) {m : ℕ} (hm : 0 < m)
    (ξ : Fin (m + 1) → ℂ) (hc : ∑ j, ξ j = 0) (i : Fin (m + 1)) (A l b s : ℝ)
    (hA : 0 < A) (hx : l * A ≤ ‖ξ i‖) (hb : 0 ≤ b) (hb₁ : b < 1) (hs : 0 ≤ s)
    (hnum : 1 ≤ ((m : ℝ) + 1) * (b / (1 + (m : ℝ) * b)) * l + (1 - b) * s)
    (hU : weightedRootEnergy ξ (fun _ => 1) ≤ ENNReal.ofReal ((913 / 500) * A)) :
    weightedRootEnergy (fun j => ξ (i.succAbove j) + ξ i / (m : ℂ)) (fun _ => 1) ≤
      ENNReal.ofReal ((913 / 500) * (s * A)) := by
  let y (j : Fin m) := ξ (i.succAbove j)
  let U := weightedRootEnergy y (fun _ => 1)
  let k := b / (1 + (m : ℝ) * b)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hC : (0 : ℝ) < 913 / 500 := by norm_num
  have hbpos := sub_pos.mpr hb₁
  have hp := (peeled_pair_budget hpair hm ξ i b hb hb₁.le).trans hU
  change ENNReal.ofReal ((913 / 500) * k * (∑ j, ‖ξ i - y j‖)) +
    ENNReal.ofReal (1 - b) * U ≤ _ at hp
  have hfin : U ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hbpos)), add_top] at hp
    exact ENNReal.ofReal_ne_top (top_unique hp)
  have hp' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hbpos.le, ENNReal.toReal_ofReal (mul_nonneg hC.le hA.le),
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hC.le hk) (sum_nonneg (fun j _ => norm_nonneg _)))] at hp'
  have hsum : (∑ j, y j) = -ξ i := by
    rw [Fin.sum_univ_succAbove ξ i] at hc
    exact eq_neg_of_add_eq_zero_right hc
  have hid : (∑ j, (ξ i - y j)) = ((m : ℂ) + 1) * ξ i := by
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hsum]
    ring
  have hdist := norm_sum_le univ (fun j => ξ i - y j)
  rw [hid, norm_mul, show (m : ℂ) + 1 = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) + 1)] at hdist
  have hdist' := (mul_le_mul_of_nonneg_left hx (show 0 ≤ (m : ℝ) + 1 by positivity)).trans hdist
  have hlow := mul_le_mul_of_nonneg_left hdist' (mul_nonneg hC.le hk)
  have hnumeric := mul_le_mul_of_nonneg_right hnum (mul_nonneg hC.le hA.le)
  have hU' : U.toReal ≤ (913 / 500) * (s * A) := by
    apply (mul_le_mul_iff_right₀ hbpos).mp
    dsimp only [k] at hlow hp' hnumeric ⊢
    nlinarith only [hp', hlow, hnumeric]
  rw [weightedRootEnergy_translate]
  change U ≤ _
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal hU'
private theorem peeled_total_radius (hcent : CentralAbsProp) {m : ℕ} (ξ : Fin m → ℂ) (A : ℝ) (hA : 0 < A)
    (hc : ∑ i, ξ i = 0)
    (hU : weightedRootEnergy ξ (fun _ => 1) ≤ ENNReal.ofReal ((913 / 500) * A)) :
    (∑ i, ‖ξ i‖) ≤ (1000 / 433) * A := by
  have h1 := hcent m ξ hc
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2 := mul_le_mul' (le_refl (ENNReal.ofReal (1 / Real.pi))) h1
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / Real.pi)] at h2
  rw [weightedRootEnergy_ones] at hU
  have h3 := h2.trans hU
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (913 / 500 : ℝ) * A)).mp h3
  have hsimp : (1 / Real.pi) * (Real.pi * (913 / 1000) * (433 / 500) * ∑ i, ‖ξ i‖) =
      (913 / 500) * (433 / 1000) * ∑ i, ‖ξ i‖ := by
    field_simp [hpi.ne'] <;> ring
  rw [hsimp] at h4
  linarith
private theorem normEnergy {m : ℕ} (ξ : Fin m → ℂ) :
    weightedRootEnergy ξ (fun _ => 1) =
      (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal
        ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖) := by
  rw [weightedRootEnergy_ones, one_div, ENNReal.ofReal_inv_of_pos Real.pi_pos]
  simp only [one_div]
end
end Erdos114Radius
open Erdos114Radius MeasureTheory Finset
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem result : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2_Aux.H1 := by
  intro m ξ A hA hc hU
  rw [← normEnergy] at hU
  refine ⟨?_, peeled_total_radius (Erdos114H3B.central_abs Erdos114H2Proof.pair_bound) ξ A hA hc hU⟩
  intro i
  by_cases hm : 2 ≤ m
  · have h := (centered_root_sharp_radius Erdos114H2Proof.pair_bound hm ξ hc i).trans hU
    have h' := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (913/500:ℝ)*A)).mp h
    linarith
  · interval_cases m
    · exact Fin.elim0 i
    · have hz : ξ 0 = 0 := by simpa only [Fin.sum_univ_one] using hc
      fin_cases i
      simpa [hz] using hA.le
theorem result2 : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2_Aux.H2 := by
  intro m hm ξ hc i A l b s hA hx hb hb₁ hs hnum hU
  rw [← normEnergy] at hU
  dsimp only
  rw [← normEnergy]
  exact centered_peeled_root_energy Erdos114H2Proof.pair_bound hm ξ hc i A l b s hA hx hb hb₁ hs hnum hU
end Child0

namespace Child2
noncomputable section
namespace EHP
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree - 1) = 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem isCentered_iff_sum_roots (p : ℂ[X]) (hp : p.Monic) (hn : 0  <  p.natDegree) :
    IsCentered p ↔ p.roots.sum = 0 := by
  rw [IsCentered, ← nextCoeff_of_natDegree_pos hn,
    (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic hp, neg_eq_zero]
end
end EHP
section
noncomputable section
open Polynomial Finset
namespace EHP
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def elementaryPolynomial {α K : Type*} [CommSemiring K] (s : Finset α) (a : α→K) : K[X] :=
  ∏ i∈s, (1+C (a i)*X)
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def elementaryCoeff {α K : Type*} [CommSemiring K] (s : Finset α) (a : α→K) (k : ℕ) : K :=
  (elementaryPolynomial s a).coeff k
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem elementaryPolynomial_insert {α K : Type*} [DecidableEq α] [CommSemiring K]
    (s : Finset α) (a : α→K) (i : α) (hi : i∉s) :
    elementaryPolynomial (insert i s) a=(1+C (a i)*X)*elementaryPolynomial s a := by
  exact Finset.prod_insert hi
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem elementaryCoeff_empty {α K : Type*} [CommSemiring K] (a : α→K) (k : ℕ) :
    elementaryCoeff ∅ a k=if k=0 then 1 else 0 := by
  simp [elementaryCoeff,elementaryPolynomial,coeff_one]
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem elementaryCoeff_zero {α K : Type*} [CommSemiring K] (s : Finset α) (a : α→K) :
    elementaryCoeff s a 0=1 := by
  classical
  simp [elementaryCoeff,elementaryPolynomial,coeff_zero_prod]
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem elementaryCoeff_insert_succ {α K : Type*} [DecidableEq α] [CommSemiring K]
    (s : Finset α) (a : α→K) (i : α) (hi : i∉s) (k : ℕ) :
    elementaryCoeff (insert i s) a (k+1)=elementaryCoeff s a (k+1)+a i*elementaryCoeff s a k := by
  unfold elementaryCoeff
  rw [elementaryPolynomial_insert s a i hi,add_mul,one_mul,mul_assoc,coeff_add,coeff_C_mul]
  simp only [coeff_X_mul]
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem elementaryCoeff_nonneg {α : Type*} (s : Finset α) (a : α→ℝ)
    (ha : ∀ i∈s,0 ≤ a i) (k : ℕ) : 0 ≤ elementaryCoeff s a k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => rw [elementaryCoeff_empty]; split_ifs <;> norm_num
  | @insert i s hi ih =>
    cases k with
    | zero => rw [elementaryCoeff_zero]; positivity
    | succ k =>
      rw [elementaryCoeff_insert_succ s a i hi]
      exact add_nonneg (ih (fun j hj => ha j (mem_insert_of_mem hj)) _)
        (mul_nonneg (ha i (mem_insert_self _ _)) (ih (fun j hj => ha j (mem_insert_of_mem hj)) _))
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem elementaryCoeff_norm_le {α : Type*} (s : Finset α) (a : α→ℂ) (k : ℕ) :
    ‖elementaryCoeff s a k‖ ≤ elementaryCoeff s (fun i => ‖a i‖) k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp [elementaryCoeff_empty]; split_ifs <;> norm_num
  | @insert i s hi ih =>
    cases k with
    | zero => simp only [elementaryCoeff_zero,norm_one,le_refl]
    | succ k =>
      rw [elementaryCoeff_insert_succ s a i hi,
        elementaryCoeff_insert_succ s (fun j => ‖a j‖) i hi]
      exact (norm_add_le _ _).trans (add_le_add (ih _)
        (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (ih _) (norm_nonneg _)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem elementaryPolynomial_derivative {α K : Type*} [DecidableEq α] [CommSemiring K]
    (s : Finset α) (a : α→K) :
    (elementaryPolynomial s a).derivative=
      ∑ i∈s, C (a i)*elementaryPolynomial (s.erase i) a := by
  unfold elementaryPolynomial
  rw [derivative_prod_finset]
  simp only [derivative_add,derivative_one,derivative_mul,derivative_C,zero_mul,
    derivative_X,mul_one,one_mul,zero_add,add_zero,mul_comm]
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem elementaryCoeff_weighted_erase_sum {α K : Type*} [DecidableEq α] [CommSemiring K]
    (s : Finset α) (a : α→K) (k : ℕ) :
    ∑ i∈s, a i*elementaryCoeff (s.erase i) a k=(k+1:ℕ)*elementaryCoeff s a (k+1) := by
  have h := congrArg (fun P:K[X] => P.coeff k) (elementaryPolynomial_derivative s a)
  simp only [coeff_derivative,finsetSum_coeff,coeff_C_mul] at h
  simpa only [elementaryCoeff,mul_comm,Nat.cast_add,Nat.cast_one] using h.symm
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem elementaryCoeff_erase_sum {α K : Type*} [DecidableEq α] [CommRing K]
    (s : Finset α) (a : α→K) (k : ℕ) :
    ∑ i∈s, elementaryCoeff (s.erase i) a k=((s.card:K)-k)*elementaryCoeff s a k := by
  have he (i:α) (hi:i∈s) : elementaryPolynomial s a=
      elementaryPolynomial (s.erase i) a+X*(C (a i)*elementaryPolynomial (s.erase i) a) := by
    have hh := elementaryPolynomial_insert (s.erase i) a i (notMem_erase _ _)
    rw [Finset.insert_erase hi] at hh
    rw [hh]
    ring
  have hp : C (s.card:K)*elementaryPolynomial s a=
      (∑ i∈s,elementaryPolynomial (s.erase i) a)+X*(elementaryPolynomial s a).derivative := by
    calc
      _=∑ i∈s,elementaryPolynomial s a := by simp
      _=∑ i∈s,(elementaryPolynomial (s.erase i) a+X*(C (a i)*elementaryPolynomial (s.erase i) a)) :=
        Finset.sum_congr rfl he
      _=_ := by rw [sum_add_distrib,← mul_sum,elementaryPolynomial_derivative]
  have h := congrArg (fun P:K[X] => P.coeff k) hp
  rw [coeff_C_mul,coeff_add,finsetSum_coeff] at h
  cases k with
  | zero => simpa only [elementaryCoeff,coeff_X_mul_zero,mul_zero,Nat.cast_zero,sub_zero,add_zero] using h.symm
  | succ k =>
    rw [coeff_X_mul,coeff_derivative] at h
    unfold elementaryCoeff
    push_cast at h ⊢
    linear_combination -h
end EHP
end
section
noncomputable section
open Polynomial Finset
namespace EHP
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem elementaryCoeff_erase_difference {α : Type*} [DecidableEq α]
    (s : Finset α) (a : α→ℝ) (i j : α) (hi : i∈s) (hj : j∈s) (hij : i ≠ j) (k : ℕ) :
    elementaryCoeff (s.erase i) a (k+1)-elementaryCoeff (s.erase j) a (k+1)=
      (a j-a i)*elementaryCoeff ((s.erase i).erase j) a k := by
  have hji : j∈s.erase i := mem_erase.mpr ⟨hij.symm,hj⟩
  have hij' : i∈s.erase j := mem_erase.mpr ⟨hij,hi⟩
  have h1 := elementaryCoeff_insert_succ ((s.erase i).erase j) a j (notMem_erase _ _) k
  have h2 := elementaryCoeff_insert_succ ((s.erase j).erase i) a i (notMem_erase _ _) k
  rw [insert_erase hji] at h1
  rw [insert_erase hij',erase_right_comm (a := j) (b := i)] at h2
  linear_combination h1-h2
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem elementaryCoeff_erase_covariance {α : Type*} [DecidableEq α]
    (s : Finset α) (a : α→ℝ) (ha : ∀ i∈s,0 ≤ a i) (k : ℕ) :
    (s.card:ℝ)*(∑ i∈s,a i*elementaryCoeff (s.erase i) a k) ≤
      (∑ i∈s,a i)*(∑ i∈s,elementaryCoeff (s.erase i) a k) := by
  let e (i:α) := elementaryCoeff (s.erase i) a k
  have hp (i:α) (hi:i∈s) (j:α) (hj:j∈s) : (a i-a j)*(e i-e j) ≤ 0 := by
    by_cases hij : i=j
    · subst j; simp
    cases k with
    | zero => simp [e,elementaryCoeff_zero]
    | succ k =>
      dsimp only [e]
      rw [elementaryCoeff_erase_difference s a i j hi hj hij k]
      have hn := elementaryCoeff_nonneg ((s.erase i).erase j) a
        (fun l hl => ha l (mem_of_mem_erase (mem_of_mem_erase hl))) k
      nlinarith [mul_nonneg (sq_nonneg (a i-a j)) hn]
  have h := Finset.sum_nonpos (s := s) (fun i hi =>
    Finset.sum_nonpos (s := s) (fun j hj => hp i hi j hj))
  have he : (∑ i∈s,∑ j∈s,(a i-a j)*(e i-e j))=
      2*((s.card:ℝ)*(∑ i∈s,a i*e i)-(∑ i∈s,a i)*(∑ i∈s,e i)) := by
    simp_rw [sub_mul,mul_sub,sum_sub_distrib]
    simp only [sum_const,nsmul_eq_mul]
    simp_rw [← mul_sum,← sum_mul]
    ring_nf
    rw [← mul_sum]
    ring
  rw [he] at h
  change (s.card:ℝ)*(∑ i∈s,a i*e i) ≤ (∑ i∈s,a i)*(∑ i∈s,e i)
  linarith
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem elementaryCoeff_step_bound {α : Type*} [DecidableEq α]
    (s : Finset α) (a : α→ℝ) (ha : ∀ i∈s,0 ≤ a i) (k : ℕ) :
    (s.card:ℝ)*((k:ℝ)+1)*elementaryCoeff s a (k+1) ≤
      ((s.card:ℝ)-k)*(∑ i∈s,a i)*elementaryCoeff s a k := by
  have h := elementaryCoeff_erase_covariance s a ha k
  rw [elementaryCoeff_weighted_erase_sum,elementaryCoeff_erase_sum] at h
  push_cast at h
  nlinarith [h]
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem elementaryCoeff_mean_bound {α : Type*} [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) (a : α→ℝ) (ha : ∀ i∈s,0 ≤ a i)
    (k : ℕ) (hk : k ≤ s.card) :
    elementaryCoeff s a k ≤ (s.card.choose k:ℝ)*((∑ i∈s,a i)/(s.card:ℝ))^k := by
  have hmpos : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hS : 0 ≤ ∑ i∈s,a i := Finset.sum_nonneg ha
  induction k with
  | zero => simp [elementaryCoeff_zero]
  | succ k ih =>
    have hk' : k ≤ s.card := by omega
    have hkR : (k:ℝ) ≤ s.card := by exact_mod_cast hk'
    have hi := ih hk'
    have hstep := elementaryCoeff_step_bound s a ha k
    have hchoose : ((k:ℝ)+1)*(s.card.choose (k+1):ℝ)=
        ((s.card:ℝ)-k)*(s.card.choose k:ℝ) := by
      have hc := congrArg (fun n:ℕ => (n:ℝ)) (Nat.choose_succ_right_eq s.card k)
      push_cast [Nat.cast_sub hk'] at hc
      nlinarith [hc]
    have hmul := mul_le_mul_of_nonneg_left hi (mul_nonneg (sub_nonneg.mpr hkR) hS)
    have he : (s.card:ℝ)*((k:ℝ)+1)*
        ((s.card.choose (k+1):ℝ)*((∑ i∈s,a i)/(s.card:ℝ))^(k+1))=
        ((s.card:ℝ)-k)*(∑ i∈s,a i)*
          ((s.card.choose k:ℝ)*((∑ i∈s,a i)/(s.card:ℝ))^k) := by
      rw [pow_succ]
      calc
        _=(((k:ℝ)+1)*(s.card.choose (k+1):ℝ))*(∑ i∈s,a i)*
            ((∑ i∈s,a i)/(s.card:ℝ))^k := by field_simp
        _=_ := by rw [hchoose]; ring
    have hpos : 0 < (s.card:ℝ)*((k:ℝ)+1) := by positivity
    apply (mul_le_mul_iff_right₀ hpos).mp
    rw [he]
    exact hstep.trans hmul
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem elementaryCoeff_norm_mean_bound {m:ℕ} (hm:0 < m) (w:Fin m→ℂ) (k:ℕ) (hk:k ≤ m)
    (W:ℝ) (hW:∑ i,‖w i‖ ≤ W) :
    ‖elementaryCoeff univ w k‖ ≤ (m.choose k:ℝ)*(W/(m:ℝ))^k := by
  have hs : (univ:Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,mem_univ _⟩
  have hmean := elementaryCoeff_mean_bound univ hs (fun i:Fin m => ‖w i‖)
    (fun i _ => norm_nonneg _) k (by simpa using hk)
  simp only [card_univ,Fintype.card_fin] at hmean
  refine (elementaryCoeff_norm_le univ w k).trans (hmean.trans ?_)
  gcongr
end EHP
end
section
noncomputable section
open Polynomial Finset
namespace EHP
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem elementaryPolynomial_natDegree {α K : Type*} [CommSemiring K] [Nontrivial K]
    (s:Finset α) (a:α→K) : (elementaryPolynomial s a).natDegree ≤ s.card := by
  unfold elementaryPolynomial
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _i∈s,1 := Finset.sum_le_sum fun i _ =>
      (natDegree_add_le _ _).trans (max_le (by simp)
        (natDegree_mul_le.trans (by simp)))
    _=_ := by simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem elementary_product_expansion {α K : Type*} [CommSemiring K] [Nontrivial K]
    (s:Finset α) (a:α→K) (t:K) :
    (∏ i∈s,(1+a i*t))=∑ j∈range (s.card+1), elementaryCoeff s a j*t^j := by
  have h := Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (elementaryPolynomial_natDegree s a)) t
  simpa only [elementaryPolynomial,elementaryCoeff,eval_prod,eval_add,eval_one,eval_mul,eval_C,eval_X] using h
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem elementary_homogeneous_expansion {α K : Type*} [Field K]
    (s:Finset α) (a:α→K) (x y:K) (hx:x ≠ 0) :
    (∏ i∈s,(x+a i*y))=∑ j∈range (s.card+1), elementaryCoeff s a j*x^(s.card-j)*y^j := by
  classical
  calc
    _=x^s.card*(∏ i∈s,(1+a i*(y/x))) := by
      rw [← Finset.prod_const,← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      field_simp
    _=x^s.card*(∑ j∈range (s.card+1),elementaryCoeff s a j*(y/x)^j) := by
      rw [elementary_product_expansion]
    _=_ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j ≤ s.card := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [div_pow,← Nat.sub_add_cancel hj',pow_add]
      field_simp
      simp only [Nat.add_sub_cancel] <;> ring
end EHP
end
section
noncomputable section
open Polynomial Finset Set
namespace EHP
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem monic_root_elementary_expansion (p:ℂ[X]) (hp:p.Monic)
    (ξ:Fin p.natDegree→ℂ) (hξ:(List.ofFn ξ:Multiset ℂ)=p.roots) :
    p=∑ j∈range (p.natDegree+1), C ((-1:ℂ)^j*elementaryCoeff univ ξ j)*X^(p.natDegree-j) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.finite_singleton (0:ℂ)).infinite_compl.mono
  intro z hz
  have hz0 : z ≠ 0 := hz
  change p.eval z=_
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots_of_monic hp,← hξ]
  simp only [Multiset.map_coe,List.map_ofFn,Multiset.prod_coe,List.prod_ofFn,Function.comp_apply]
  have he := elementary_homogeneous_expansion (univ:Finset (Fin p.natDegree)) ξ z (-1) hz0
  simp only [card_univ,Fintype.card_fin,mul_neg_one,← sub_eq_add_neg] at he
  rw [he]
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  apply Finset.sum_congr rfl
  intros
  ring
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem monic_root_elementary_coeff (p:ℂ[X]) (hp:p.Monic)
    (ξ:Fin p.natDegree→ℂ) (hξ:(List.ofFn ξ:Multiset ℂ)=p.roots)
    (j:ℕ) (hj:j ≤ p.natDegree) :
    p.coeff (p.natDegree-j)=(-1:ℂ)^j*elementaryCoeff univ ξ j := by
  have he := congrArg (fun Q:ℂ[X] => Q.coeff (p.natDegree-j))
    (monic_root_elementary_expansion p hp ξ hξ)
  rw [he]
  simp only [finsetSum_coeff,coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le hj))]
  · simp
  · intro b hb hbj
    have hb' := mem_range.mp hb
    have hne : p.natDegree-j ≠ p.natDegree-b := by omega
    simp [hne,hne.symm]
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem monic_coefficient_root_mean_bound (p:ℂ[X]) (hp:p.Monic) (hn:0 < p.natDegree)
    (ξ:Fin p.natDegree→ℂ) (hξ:(List.ofFn ξ:Multiset ℂ)=p.roots)
    (j:ℕ) (hj:j ≤ p.natDegree) :
    ‖p.coeff (p.natDegree-j)‖ ≤ (p.natDegree.choose j:ℝ)*
      ((∑ i,‖ξ i‖)/(p.natDegree:ℝ))^j := by
  rw [monic_root_elementary_coeff p hp ξ hξ j hj]
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact elementaryCoeff_norm_mean_bound hn ξ j hj _ le_rfl
end EHP
end
section
noncomputable section
open Finset Polynomial
namespace EHP
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem monic_newton_coefficient_bound (G : ℂ[X]) (hG : G.Monic)
    (ξ : Fin G.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=G.roots)
    (k : ℕ) (hk : k ≤ G.natDegree) :
    (k:ℝ)*‖G.coeff (G.natDegree-k)‖ ≤
      ∑ j∈range k, ‖G.coeff (G.natDegree-j)‖*‖∑ i, ξ i^(k-j)‖ := by
  classical
  have he (j : ℕ) (hj : j ≤ G.natDegree) : ‖G.coeff (G.natDegree-j)‖=‖G.roots.esymm j‖ := by
    rw [Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits G) (Nat.sub_le _ _),
      Nat.sub_sub_self hj,hG.leadingCoeff,one_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  have hn := congrArg (fun q => (MvPolynomial.aeval ξ) q)
    (MvPolynomial.mul_esymm_eq_sum (Fin G.natDegree) ℂ k)
  simp only [map_mul,map_sum,map_natCast,map_pow,map_neg,map_one,MvPolynomial.aeval_esymm_eq_multiset_esymm,
    Fin.univ_val_map,hξ,MvPolynomial.psum,MvPolynomial.aeval_X] at hn
  rw [he k hk]
  calc
    (k:ℝ)*‖G.roots.esymm k‖ = ‖(k:ℂ)*G.roots.esymm k‖ := by simp
    _ = ‖∑ a∈(antidiagonal k).filter (fun a : ℕ×ℕ => a.1 < k),
        (-1:ℂ)^a.1*G.roots.esymm a.1*(∑ i, ξ i^a.2)‖ := by
      rw [hn,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    _ ≤ ∑ a∈(antidiagonal k).filter (fun a : ℕ×ℕ => a.1 < k),
        ‖G.roots.esymm a.1‖*‖∑ i, ξ i^a.2‖ := by
      apply (norm_sum_le _ _).trans_eq
      simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    _ = _ := by
      rw [Finset.sum_filter,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ]
      simp only [lt_irrefl,if_false,add_zero]
      apply Finset.sum_congr rfl
      intro j hj
      rw [if_pos (mem_range.mp hj),he j ((mem_range.mp hj).le.trans hk)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem centered_monic_coefficient_majorant (G : ℂ[X]) (hG : G.Monic) (hc : IsCentered G)
    (hm : 0 < G.natDegree) (ξ : Fin G.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=G.roots)
    (S : ℝ) (hs : ∑ i, ‖ξ i‖ ≤ S) (P B : ℕ → ℝ)
    (hP : ∀ h, 1 ≤ h → h ≤ G.natDegree → ‖∑ i, ξ i^h‖ ≤ P h)
    (h₀ : 1 ≤ B 0) (h₁ : 0 ≤ B 1)
    (hB : ∀ j, 2 ≤ j → j ≤ G.natDegree →
      min ((G.natDegree.choose j:ℝ)*(S/(G.natDegree:ℝ))^j)
        ((∑ l∈range j, B l*P (j-l))/(j:ℝ)) ≤ B j) :
    ∀ j, j ≤ G.natDegree → ‖G.coeff (G.natDegree-j)‖ ≤ B j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases hj₀ : j=0
    · subst j
      simpa [G.coeff_natDegree,hG.leadingCoeff] using h₀
    by_cases hj₁ : j=1
    · subst j
      rw [show G.coeff (G.natDegree-1)=0 from hc,norm_zero]
      exact h₁
    have hj₂ : 2 ≤ j := by omega
    apply le_trans _ (hB j hj₂ hj)
    refine le_min ?_ ?_
    · apply (monic_coefficient_root_mean_bound G hG hm ξ hξ j hj).trans
      have hnn : 0 ≤ ∑ i, ‖ξ i‖ := Finset.sum_nonneg (fun i _ => norm_nonneg _)
      gcongr
    · apply (le_div_iff₀ (by positivity : (0:ℝ) < j)).mpr
      rw [mul_comm]
      apply (monic_newton_coefficient_bound G hG ξ hξ j hj).trans
      apply Finset.sum_le_sum
      intro l hl
      have hlj := mem_range.mp hl
      have hleft := ih l hlj (hlj.le.trans hj)
      exact mul_le_mul hleft (hP (j-l) (by omega) ((Nat.sub_le _ _).trans hj))
        (norm_nonneg _) ((norm_nonneg _).trans hleft)
end EHP
end
section
noncomputable section
open Polynomial Finset
namespace EHP
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def labeledPolynomial {m : ℕ} (ξ : Fin m → ℂ) : ℂ[X] := ∏ j, (X-C (ξ j))
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem labeledPolynomial_monic {m : ℕ} (ξ : Fin m → ℂ) : (labeledPolynomial ξ).Monic :=
  monic_prod_X_sub_C ξ univ
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem labeledPolynomial_degree {m : ℕ} (ξ : Fin m → ℂ) : (labeledPolynomial ξ).natDegree=m := by
  simp [labeledPolynomial]
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem labeledPolynomial_ofMultiset {m : ℕ} (ξ : Fin m → ℂ) :
    labeledPolynomial ξ = ofMultiset (List.ofFn ξ : Multiset ℂ) := by
  simp only [labeledPolynomial,ofMultiset_apply,Multiset.map_coe,List.map_ofFn,
    Multiset.prod_coe,List.prod_ofFn,Function.comp_apply]
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem labeledPolynomial_roots {m : ℕ} (ξ : Fin m → ℂ) :
    (labeledPolynomial ξ).roots=(List.ofFn ξ : Multiset ℂ) := by
  rw [labeledPolynomial_ofMultiset,roots_ofMultiset]
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem labeledPolynomial_of_enumeration (P : ℂ[X]) (hP : P.Monic) {m : ℕ} (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=P.roots) : labeledPolynomial ξ=P := by
  rw [labeledPolynomial_ofMultiset,hξ]
  exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP
    (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def peelBinomial (m k d : ℕ) : ℤ :=
  (if d=0 then 0 else (k.choose (d-1):ℤ))-(m:ℤ)*(k.choose d:ℤ)
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem coeff_peeled_monomial (a : ℂ) (m k d : ℕ) :
    (((X-C ((m:ℂ)*a))*(X+C a)^k).coeff d) =
      (peelBinomial m k d:ℂ)*a^(k+1-d) := by
  cases d with
  | zero =>
    simp [sub_mul,coeff_sub,coeff_C_mul,coeff_X_add_C_pow,peelBinomial,pow_succ]
    <;> ring
  | succ d =>
    simp only [sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul,coeff_X_add_C_pow,peelBinomial,
      Nat.succ_ne_zero,if_false,Nat.succ_sub_one,Int.cast_sub,Int.cast_natCast,Int.cast_mul]
    by_cases hd : d+1 ≤ k
    · rw [show k+1-(d+1)=k-d by omega,show k-d=(k-(d+1))+1 by omega,pow_succ]
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : k < d+1),Nat.cast_zero]
      rw [show k+1-(d+1)=k-d by omega]
      ring
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem peelBinomial_zero {m k d : ℕ} (h : k+1 < d) : peelBinomial m k d=0 := by
  simp [peelBinomial,show d ≠ 0 by omega,Nat.choose_eq_zero_of_lt (by omega : k < d-1),
    Nat.choose_eq_zero_of_lt (by omega : k < d)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem labeledPolynomial_remove {m : ℕ} (hm : 0 < m) (ξ : Fin (m+1) → ℂ) (i : Fin (m+1)) :
    let a := ξ i/(m:ℂ)
    let J := labeledPolynomial (fun j => ξ (i.succAbove j)+a)
    labeledPolynomial ξ=(X-C ((m:ℂ)*a))*J.comp (X+C a) := by
  dsimp only
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  change (∏ j, (X-C (ξ j))) = _
  rw [Fin.prod_univ_succAbove (fun j => (X-C (ξ j))) i,
    show (m:ℂ)*(ξ i/(m:ℂ))=ξ i by field_simp]
  unfold labeledPolynomial
  rw [Polynomial.prod_comp]
  congr 1
  apply prod_congr rfl
  intro j _
  rw [sub_comp,X_comp,C_comp,map_add]
  ring
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem coeff_peeled_polynomial (J : ℂ[X]) (m : ℕ) (hd : J.natDegree=m) (a : ℂ) (d : ℕ) :
    (((X-C ((m:ℂ)*a))*J.comp (X+C a)).coeff d) =
      ∑ q∈range (m+1), J.coeff (m-q)*(peelBinomial m (m-q) d:ℂ)*a^(m-q+1-d) := by
  have hsum : J=∑ q∈range (m+1), C (J.coeff (m-q))*X^(m-q) := by
    apply (J.as_sum_range_C_mul_X_pow' (n:=m+1) (by omega)).trans
    simpa only [Nat.add_sub_cancel] using
      (sum_range_reflect (fun q => C (J.coeff q)*X^q) (m+1)).symm
  conv_lhs => rw [hsum]
  rw [Polynomial.sum_comp,mul_sum,finsetSum_coeff]
  apply sum_congr rfl
  intro q _
  rw [mul_comp,C_comp,pow_comp,X_comp,mul_left_comm,coeff_C_mul,coeff_peeled_monomial]
  ring
end EHP
end
section
noncomputable section
open Polynomial
namespace EHP
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def monicIteratedDerivative (F : ℂ[X]) (k : ℕ) : ℂ[X] :=
  C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem iterated_derivative_top_coeff (F : ℂ[X]) (hF : F.Monic)
    (k : ℕ) (hk : k ≤ F.natDegree) :
    (derivative^[k] F).coeff (F.natDegree-k) = (F.natDegree.descFactorial k : ℂ) := by
  rw [coeff_iterate_derivative, Nat.sub_add_cancel hk, hF.coeff_natDegree,
    nsmul_eq_mul, mul_one]
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem monicIteratedDerivative_natDegree (F : ℂ[X]) (hF : F.Monic)
    (k : ℕ) (hk : k ≤ F.natDegree) :
    (monicIteratedDerivative F k).natDegree = F.natDegree-k := by
  have hc : (F.natDegree.descFactorial k : ℂ)  ≠  0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  rw [monicIteratedDerivative, natDegree_C_mul (inv_ne_zero hc)]
  apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_iterate_derivative F k)
  rw [iterated_derivative_top_coeff F hF k hk]
  exact hc
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem monicIteratedDerivative_monic (F : ℂ[X]) (hF : F.Monic)
    (k : ℕ) (hk : k ≤ F.natDegree) : (monicIteratedDerivative F k).Monic := by
  have hc : (F.natDegree.descFactorial k : ℂ)  ≠  0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  change (monicIteratedDerivative F k).leadingCoeff = 1
  rw [← coeff_natDegree, monicIteratedDerivative_natDegree F hF k hk,
    monicIteratedDerivative, coeff_C_mul, iterated_derivative_top_coeff F hF k hk,
    inv_mul_cancel₀ hc]
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem monicIteratedDerivative_centered (F : ℂ[X]) (hF : F.Monic)
    (hcenter : IsCentered F) (k : ℕ) (hk : k  <  F.natDegree) :
    IsCentered (monicIteratedDerivative F k) := by
  change (monicIteratedDerivative F k).coeff ((monicIteratedDerivative F k).natDegree-1) = 0
  rw [monicIteratedDerivative_natDegree F hF k hk.le,
    monicIteratedDerivative, coeff_C_mul, coeff_iterate_derivative,
    show F.natDegree-k-1+k = F.natDegree-1 by omega]
  change F.coeff (F.natDegree-1) = 0 at hcenter
  rw [hcenter, smul_zero, mul_zero]
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem monicIteratedDerivative_identity (F : ℂ[X]) (k : ℕ) (hk : k ≤ F.natDegree) :
    derivative^[k] F = C (F.natDegree.descFactorial k : ℂ)*monicIteratedDerivative F k := by
  have hc : (F.natDegree.descFactorial k : ℂ)  ≠  0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  rw [monicIteratedDerivative, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]
end EHP
end
section
namespace EHP
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def interpolationRootCoefficient {𝕜 : Type*} [Field 𝕜] (m : ℕ) (A : 𝕜) (i : ℕ) : 𝕜 :=
  let S := 1000*A/433
  let D := (S+A)/((m:𝕜)-1)
  match i with
  | 0 => 1
  | 1 => 0
  | 2 => (A^2+(S-A)*D)/2
  | 3 => (A^3+(S-A)*D^2)/3
  | j+4 => (Nat.fast_choose m (j+4):𝕜)*(S/(m:𝕜))^(j+4)
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def interpolationSliceBound {𝕜 : Type*} [Field 𝕜] (n k : ℕ) (A s H v : 𝕜) (j : ℕ) : 𝕜 :=
  s*(2*s)^(k-(j+1))*(n.descFactorial k:𝕜)*v^(n-k)/(j.factorial:𝕜)+
    (Nat.fast_choose n j:𝕜)*(H+(1000*A/433)/((n-k:ℕ):𝕜))^(n-j)
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def interpolationCoefficientBound {𝕜 : Type*} [Field 𝕜] (n k : ℕ) (A : 𝕜) (U : ℕ → 𝕜)
    (j : ℕ) : 𝕜 :=
  if j < k then U j else
    ((Nat.fast_choose n (n-j):𝕜)/(Nat.fast_choose (n-k) (n-j):𝕜))*interpolationRootCoefficient (n-k) A (n-j)
end EHP
end
section
open Finset
namespace EHP.Certificates
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def peelCap (g : Array ℕ) (j : ℕ) : ℚ := (g[j]?.getD 0:ℚ)/10^50
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def peelMean (n j : ℕ) : ℚ := (Nat.fast_choose n j:ℚ)*((1000/433)/(n:ℚ))^j
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def peelNewton (g : Array ℕ) (j : ℕ) (h : ℚ) : ℚ :=
  (∑ i∈range j, if j-i=1 then 0 else peelCap g i*(1000/433)*h^(j-i-1))/(j:ℚ)
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def peelWeight (m k d : ℕ) : ℚ :=
  |(if d=0 then 0 else (Nat.fast_choose k (d-1):ℚ))-(m:ℚ)*Nat.fast_choose k d|
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def peelTranslated (m j : ℕ) (prev : Array ℕ) (h s : ℚ) : ℚ :=
  ∑ q∈range (m+1), peelCap prev q*s^q*(h/(m:ℚ))^(j-q)*peelWeight m (m-q) (m+1-j)
inductive PeelInterval where
  | newton (upper : ℚ)
  | translated (upper share scale : ℚ)
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def PeelInterval.upper : PeelInterval → ℚ
  | .newton h | .translated h _ _ => h
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def PeelInterval.valid (c : PeelInterval) (m j : ℕ) (prev curr : Array ℕ) (lo : ℚ) : Prop :=
  lo ≤ c.upper ∧ c.upper ≤ 1 ∧ match c with
    | .newton h => peelNewton curr j h ≤ peelCap curr j
    | .translated h b s =>
      0 ≤ b ∧ b < 1 ∧ 0 < s ∧ 1 ≤ ((m:ℚ)+1)*(b/(1+(m:ℚ)*b))*lo+(1-b)*s ∧
      peelTranslated m j prev h s ≤ peelCap curr j
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
instance instDecidablePeelInterval (c : PeelInterval) (m j : ℕ) (prev curr : Array ℕ) (lo : ℚ) :
    Decidable (c.valid m j prev curr lo) := by cases c <;> unfold PeelInterval.valid <;> infer_instance
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def peelCover (m j : ℕ) (prev curr : Array ℕ) (lo : ℚ) : List PeelInterval → Bool
  | [] => decide (1 ≤ lo)
  | c::cs => decide (c.valid m j prev curr lo) && peelCover m j prev curr c.upper cs
inductive PeelCoefficientProof where
  | mean
  | intervals (cells : List PeelInterval)
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def PeelCoefficientProof.valid (p : PeelCoefficientProof) (m j : ℕ) (prev curr : Array ℕ) : Prop :=
  match p with
  | .mean => peelMean (m+1) j ≤ peelCap curr j
  | .intervals cells => peelCover m j prev curr 0 cells=true
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
instance instDecidablePeelCoefficient (p : PeelCoefficientProof) (m j : ℕ) (prev curr : Array ℕ) :
    Decidable (p.valid m j prev curr) := by cases p <;> unfold PeelCoefficientProof.valid <;> infer_instance
end EHP.Certificates
end
namespace EHP
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem exists_root_enumeration (P : ℂ[X]) :
    ∃ ξ : Fin P.natDegree → ℂ, (List.ofFn ξ : Multiset ℂ) = P.roots := by
  let L := P.roots.toList
  have hl : L.length = P.natDegree := by
    simp only [L, Multiset.length_toList, ← (IsAlgClosed.splits P).natDegree_eq_card_roots]
  let ξ : Fin P.natDegree → ℂ := fun i => L.get (Fin.cast hl.symm i)
  refine ⟨ξ, ?_⟩
  have he : List.ofFn ξ = L := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hj
      simp [ξ, List.get_eq_getElem]
  rw [he]
  exact Multiset.coe_toList _
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem root_enumeration_eval_eq_zero (P : ℂ[X]) {m : ℕ} (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ) = P.roots) (j : Fin m) : P.eval (ξ j) = 0 := by
  apply Polynomial.isRoot_of_mem_roots
  rw [← hξ]
  simp only [Multiset.mem_coe, List.mem_ofFn]
  exact ⟨j, rfl⟩
end
end EHP
namespace EHP
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem root_radius_of_coefficient_sum (P : ℂ[X]) (d : ℕ) (hdeg : P.natDegree ≤ d)
    (B : ℕ → ℝ) (hb : ∀ i < d, ‖P.coeff i‖ ≤ B i) (r : ℝ) (hr : 0 < r)
    (hdom : (∑ i∈range d, B i*r^i) < ‖P.coeff d‖*r^d)
    (z : ℂ) (hz : P.eval z=0) : ‖z‖ < r := by
  by_contra! hout
  let t := ‖z‖/r
  have ht : 1 ≤ t := (one_le_div hr).mpr hout
  have hrt : r*t=‖z‖ := by dsimp [t]; field_simp
  have hsum := Polynomial.eval_eq_sum_range' (p:=P) (hdeg.trans_lt (Nat.lt_succ_self d)) z
  rw [hz,sum_range_succ] at hsum
  have htop : P.coeff d*z^d= -(∑ i∈range d, P.coeff i*z^i) := by
    linear_combination -hsum
  have he := congrArg norm htop
  simp only [norm_mul,norm_pow,norm_neg] at he
  have hh (i : ℕ) (hi : i∈range d) :
      ‖P.coeff i*z^i‖ ≤ B i*r^i*t^d := by
    have hi' := mem_range.mp hi
    rw [norm_mul,norm_pow,←hrt,mul_pow,←mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hb i hi') (pow_nonneg hr.le i))
      (pow_le_pow_right₀ ht hi'.le) (pow_nonneg (zero_le_one.trans ht) i)
      (mul_nonneg ((norm_nonneg _).trans (hb i hi')) (pow_nonneg hr.le i))
  have hle := (norm_sum_le (range d) (fun i => P.coeff i*z^i)).trans (sum_le_sum hh)
  rw [←sum_mul,←he,←hrt,mul_pow,←mul_assoc] at hle
  exact hdom.not_ge ((mul_le_mul_iff_left₀ (pow_pos (zero_lt_one.trans_le ht) d)).mp hle)
end
end EHP
namespace EHP
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem descFactorial_choose_comm (n k j:ℕ) :
    (n-j).descFactorial k*n.choose j=n.descFactorial k*(n-k).choose j := by
  have h1 := Nat.descFactorial_mul_descFactorial (k := j) (m := j+k) (n := n) (by omega)
  have h2 := Nat.descFactorial_mul_descFactorial (k := k) (m := j+k) (n := n) (by omega)
  simp only [Nat.add_sub_cancel_left,Nat.add_sub_cancel_right] at h1 h2
  rw [Nat.descFactorial_eq_factorial_mul_choose n j] at h1
  rw [Nat.descFactorial_eq_factorial_mul_choose (n-k) j] at h2
  apply Nat.mul_left_cancel (Nat.factorial_pos j)
  calc
    _=(n-j).descFactorial k*(j.factorial*n.choose j) := by ring
    _=n.descFactorial (j+k) := h1
    _=(j.factorial*(n-k).choose j)*n.descFactorial k := h2.symm
    _=_ := by ring
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem monicIteratedDerivative_coefficient_ratio (F:ℂ[X]) (k j:ℕ)
    (hk:k ≤ F.natDegree) (hj:j ≤ F.natDegree-k) :
    ((F.natDegree.choose j:ℂ)/((F.natDegree-k).choose j:ℂ))*
      (monicIteratedDerivative F k).coeff (F.natDegree-k-j)=F.coeff (F.natDegree-j) := by
  have hdf : (F.natDegree.descFactorial k:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  have hchoose : ((F.natDegree-k).choose j:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hj).ne'
  have hindex : F.natDegree-k-j+k=F.natDegree-j := by omega
  have he : ((F.natDegree-j).descFactorial k:ℂ)*(F.natDegree.choose j:ℂ)=
      (F.natDegree.descFactorial k:ℂ)*((F.natDegree-k).choose j:ℂ) := by
    exact_mod_cast descFactorial_choose_comm F.natDegree k j
  rw [monicIteratedDerivative,coeff_C_mul,coeff_iterate_derivative,hindex,nsmul_eq_mul]
  field_simp
  linear_combination F.coeff (F.natDegree-j)*he
end
end EHP
section
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
namespace EHP
open Certificates
variable (E : (m : ℕ) → (Fin m → ℂ) → ℝ → Prop)
variable (hRad : ∀ (m : ℕ) (ξ : Fin m → ℂ) (A : ℝ), 0  <  A → (∑ j, ξ j)=0 →
      E m ξ A → (∀ i, ‖ξ i‖ ≤ A) ∧ (∑ i, ‖ξ i‖) ≤ (1000/433)*A)
variable (hPeel : ∀ (m : ℕ), (0  <  m) → ∀ (ξ : Fin (m+1) → ℂ), (∑ j, ξ j)=0 →
      ∀ (i : Fin (m+1)) (A l b s : ℝ), 0  <  A → l*A ≤ ‖ξ i‖ →
      0 ≤ b → b  <  1 → 0 ≤ s → 1 ≤ ((m:ℝ)+1)*(b/(1+(m:ℝ)*b))*l+(1-b)*s →
      E (m+1) ξ A → E m (fun j => ξ (i.succAbove j)+ξ i/(m:ℂ)) (s*A))
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def PeeledCoefficientBounds (m : ℕ) (g : Array ℕ) : Prop :=
  ∀ (ξ : Fin m → ℂ) (A : ℝ), 0 < A → (∑ i, ξ i)=0 →
    E _ ξ A →
    ∀ j, j ≤ m → ‖(labeledPolynomial ξ).coeff (m-j)‖ ≤ (peelCap g j:ℝ)*A^j
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem peelCap_nonneg (g : Array ℕ) (j : ℕ) : 0 ≤ (peelCap g j:ℝ) := by
  unfold peelCap
  positivity
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem enumeration_sum_eq {m k : ℕ} {V : Type*} [AddCommMonoid V]
    (ξ : Fin m → ℂ) (η : Fin k → ℂ) (f : ℂ → V)
    (h : (List.ofFn ξ : Multiset ℂ)=(List.ofFn η : Multiset ℂ)) :
    (∑ i, f (ξ i))=∑ i, f (η i) := by
  have hs := congrArg (fun r : Multiset ℂ => (r.map f).sum) h
  simpa only [Multiset.map_coe,List.map_ofFn,Multiset.sum_coe,List.sum_ofFn,
    Function.comp_apply] using hs
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem labeled_coefficient_mean {m : ℕ} (hm : 0 < m) (ξ : Fin m → ℂ) (j : ℕ) (hj : j ≤ m) :
    ‖(labeledPolynomial ξ).coeff (m-j)‖ ≤ (m.choose j:ℝ)*((∑ i, ‖ξ i‖)/(m:ℝ))^j := by
  let P := labeledPolynomial ξ
  have hd : P.natDegree=m := labeledPolynomial_degree ξ
  obtain ⟨η,hη⟩ := exists_root_enumeration P
  have he := enumeration_sum_eq η ξ (fun z => ‖z‖) (hη.trans (labeledPolynomial_roots ξ))
  have h := monic_coefficient_root_mean_bound P (labeledPolynomial_monic ξ) (by omega) η hη j (by omega)
  simpa only [hd,he] using h
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem labeled_coefficient_newton {m : ℕ} (ξ : Fin m → ℂ) (j : ℕ) (hj : j ≤ m) :
    (j:ℝ)*‖(labeledPolynomial ξ).coeff (m-j)‖ ≤
      ∑ q∈range j, ‖(labeledPolynomial ξ).coeff (m-q)‖*‖∑ i, ξ i^(j-q)‖ := by
  let P := labeledPolynomial ξ
  have hd : P.natDegree=m := labeledPolynomial_degree ξ
  obtain ⟨η,hη⟩ := exists_root_enumeration P
  have he (s : ℕ) : (∑ i, η i^s)=∑ i, ξ i^s :=
    enumeration_sum_eq η ξ (fun z => z^s) (hη.trans (labeledPolynomial_roots ξ))
  have h := monic_newton_coefficient_bound P (labeledPolynomial_monic ξ) η hη j (by omega)
  simpa only [he,hd] using h
include hRad in
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem peeled_total_radius {m : ℕ} (ξ : Fin m → ℂ) (A : ℝ) (hA : 0 < A)
    (hc : ∑ i, ξ i=0)
    (hU : E _ ξ A) :
    (∑ i, ‖ξ i‖) ≤ (1000/433)*A := (hRad _ ξ A hA hc hU).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem peeled_mean_bound {m : ℕ} (hm : 0 < m) (ξ : Fin m → ℂ) (A : ℝ) (hA : 0 < A)
    (hr : (∑ i, ‖ξ i‖) ≤ (1000/433)*A) (j : ℕ) (hj : j ≤ m) :
    ‖(labeledPolynomial ξ).coeff (m-j)‖ ≤ (peelMean m j:ℝ)*A^j := by
  apply (labeled_coefficient_mean hm ξ j hj).trans
  have hq : (∑ i, ‖ξ i‖)/(m:ℝ) ≤ ((1000/433)/(m:ℝ))*A := by
    convert div_le_div_of_nonneg_right hr (by positivity : 0 ≤ (m:ℝ)) using 1 <;> first | rfl | ring
  unfold peelMean
  push_cast [←Nat.choose_eq_fast_choose]
  rw [mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq j) (by positivity)
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem peeled_power_bound {m : ℕ} (ξ : Fin m → ℂ) (A h : ℝ) (hA : 0 < A) (hh : 0 ≤ h)
    (hmax : ∀ i, ‖ξ i‖ ≤ h*A) (hr : (∑ i, ‖ξ i‖) ≤ (1000/433)*A)
    (s : ℕ) (hs : 1 ≤ s) : ‖∑ i, ξ i^s‖ ≤ (1000/433)*h^(s-1)*A^s := by
  have hp (i) : ‖ξ i‖^s=‖ξ i‖*‖ξ i‖^(s-1) := by
    conv_lhs => rw [←Nat.sub_add_cancel hs,pow_succ']
  calc
    _ ≤ ∑ i, ‖ξ i‖^s := by simpa only [norm_pow] using norm_sum_le univ (fun i => ξ i^s)
    _ ≤ ∑ i, ‖ξ i‖*(h*A)^(s-1) := sum_le_sum (fun i _ => by
      rw [hp]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hmax i) _) (norm_nonneg _))
    _ ≤ ((1000/433)*A)*(h*A)^(s-1) := by rw [←sum_mul]; gcongr
    _ = _ := by
      have ha : A^s=A^(s-1)*A := by conv_lhs => rw [←Nat.sub_add_cancel hs,pow_succ]
      rw [mul_pow,ha]; ring
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem peeled_newton_bound {m : ℕ} (ξ : Fin m → ℂ) (A : ℝ) (hA : 0 < A)
    (g : Array ℕ) (h : ℚ) (hh : 0 ≤ h) (hc : ∑ i, ξ i=0)
    (hmax : ∀ i, ‖ξ i‖ ≤ (h:ℝ)*A) (hr : (∑ i, ‖ξ i‖) ≤ (1000/433)*A)
    (j : ℕ) (hj : 2 ≤ j) (hjm : j ≤ m)
    (hprev : ∀ q, q < j → ‖(labeledPolynomial ξ).coeff (m-q)‖ ≤ (peelCap g q:ℝ)*A^q) :
    ‖(labeledPolynomial ξ).coeff (m-j)‖ ≤ (peelNewton g j h:ℝ)*A^j := by
  let B (q : ℕ) := if j-q=1 then (0:ℚ) else peelCap g q*(1000/433)*h^(j-q-1)
  have hb (q : ℕ) (hq : q < j) :
      ‖(labeledPolynomial ξ).coeff (m-q)‖*‖∑ i, ξ i^(j-q)‖ ≤ (B q:ℝ)*A^j := by
    by_cases he : j-q=1
    · simp [B,he,hc]
    have hP := peeled_power_bound ξ A h hA (Rat.cast_nonneg.mpr hh) hmax hr (j-q) (by omega)
    have he' := mul_le_mul (hprev q hq) hP (norm_nonneg _) (mul_nonneg (peelCap_nonneg _ _) (pow_pos hA _).le)
    dsimp only [B]
    rw [if_neg he]
    push_cast
    apply he'.trans_eq
    have hpow : A^q*A^(j-q)=A^j := by rw [←pow_add,Nat.add_sub_of_le hq.le]
    linear_combination ((peelCap g q:ℝ)*(1000/433)*(h:ℝ)^(j-q-1))*hpow
  have ht := (labeled_coefficient_newton ξ j hjm).trans (sum_le_sum (fun q hq => hb q (mem_range.mp hq)))
  rw [←sum_mul] at ht
  have hj' : 0 < (j:ℝ) := by positivity
  apply (mul_le_mul_iff_right₀ hj').mp
  apply ht.trans_eq
  change _=(j:ℝ)*((((∑ q∈range j,B q)/(j:ℚ):ℚ):ℝ)*A^j)
  push_cast
  field_simp [hj'.ne']
end EHP
end
section
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
namespace EHP
open Certificates
variable (E : (m : ℕ) → (Fin m → ℂ) → ℝ → Prop)
variable (hRad : ∀ (m : ℕ) (ξ : Fin m → ℂ) (A : ℝ), 0  <  A → (∑ j, ξ j)=0 →
      E m ξ A → (∀ i, ‖ξ i‖ ≤ A) ∧ (∑ i, ‖ξ i‖) ≤ (1000/433)*A)
variable (hPeel : ∀ (m : ℕ), (0  <  m) → ∀ (ξ : Fin (m+1) → ℂ), (∑ j, ξ j)=0 →
      ∀ (i : Fin (m+1)) (A l b s : ℝ), 0  <  A → l*A ≤ ‖ξ i‖ →
      0 ≤ b → b  <  1 → 0 ≤ s → 1 ≤ ((m:ℝ)+1)*(b/(1+(m:ℝ)*b))*l+(1-b)*s →
      E (m+1) ξ A → E m (fun j => ξ (i.succAbove j)+ξ i/(m:ℂ)) (s*A))
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem peelWeight_cast (m k d : ℕ) :
    (peelWeight m k d:ℝ)=‖(peelBinomial m k d:ℂ)‖ := by
  rw [Complex.norm_intCast]
  by_cases hd : d=0 <;> simp [peelWeight,peelBinomial,hd,←Nat.choose_eq_fast_choose,
    Rat.cast_abs]
include hPeel in
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem peeled_translation_bound {m : ℕ} (hm : 0 < m) (ξ : Fin (m+1) → ℂ)
    (hc : ∑ j, ξ j=0) (i : Fin (m+1)) (A : ℝ) (hA : 0 < A)
    (hU : E _ ξ A)
    (prev : Array ℕ) (hprev : PeeledCoefficientBounds E m prev)
    (lo hi b s : ℚ) (hx₀ : (lo:ℝ)*A ≤ ‖ξ i‖) (hx₁ : ‖ξ i‖ ≤ (hi:ℝ)*A)
    (hhi : 0 ≤ hi) (hb : 0 ≤ b) (hb₁ : b < 1) (hs : 0 < s)
    (hnum : 1 ≤ ((m:ℚ)+1)*(b/(1+(m:ℚ)*b))*lo+(1-b)*s)
    (j : ℕ) (hj : j ≤ m+1) :
    ‖(labeledPolynomial ξ).coeff (m+1-j)‖ ≤ (peelTranslated m j prev hi s:ℝ)*A^j := by
  let a := ξ i/(m:ℂ)
  let η (k : Fin m) := ξ (i.succAbove k)+a
  let J := labeledPolynomial η
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hmC : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have ha : (m:ℂ)*a=ξ i := by dsimp [a]; field_simp
  have hη : ∑ k, η k=0 := by
    rw [Fin.sum_univ_succAbove ξ i] at hc
    simp only [η,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,ha]
    rwa [add_comm]
  have hnum' := (Rat.cast_le (K:=ℝ)).mpr hnum
  push_cast at hnum'
  have hE := hPeel _ hm ξ hc i A lo b s hA hx₀ (Rat.cast_nonneg.mpr hb)
    (by exact_mod_cast hb₁ : (b:ℝ) < 1) (Rat.cast_nonneg.mpr hs.le) hnum' hU
  have hJ := hprev η ((s:ℝ)*A) (mul_pos (Rat.cast_pos.mpr hs) hA) hη hE
  have hav : ‖a‖ ≤ ((hi:ℝ)/(m:ℝ))*A := by
    simp only [a,norm_div,Complex.norm_natCast]
    convert div_le_div_of_nonneg_right hx₁ hm'.le using 1 <;> first | rfl | ring
  change ‖(labeledPolynomial ξ).coeff (m+1-j)‖ ≤ _
  rw [show labeledPolynomial ξ=(X-C ((m:ℂ)*a))*J.comp (X+C a) from labeledPolynomial_remove hm ξ i,
    coeff_peeled_polynomial J m (labeledPolynomial_degree η)]
  apply (norm_sum_le _ _).trans
  unfold peelTranslated
  push_cast only [Rat.cast_sum,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_natCast]
  rw [sum_mul]
  apply sum_le_sum
  intro q hq
  have hqm : q ≤ m := Nat.le_of_lt_succ (mem_range.mp hq)
  rw [peelWeight_cast,norm_mul,norm_mul,norm_pow]
  by_cases hqj : q ≤ j
  · have hex : m-q+1-(m+1-j)=j-q := by omega
    rw [hex]
    have hh := mul_le_mul (mul_le_mul_of_nonneg_right (hJ q hqm)
      (norm_nonneg (peelBinomial m (m-q) (m+1-j):ℂ)))
      (pow_le_pow_left₀ (norm_nonneg _) hav (j-q)) (pow_nonneg (norm_nonneg _) _)
      (mul_nonneg (mul_nonneg (peelCap_nonneg prev q)
        (pow_nonneg (mul_nonneg (Rat.cast_nonneg.mpr hs.le) hA.le) _)) (norm_nonneg _))
    apply hh.trans_eq
    rw [mul_pow,mul_pow]
    have hp : A^q*A^(j-q)=A^j := by rw [←pow_add,Nat.add_sub_of_le hqj]
    linear_combination ((peelCap prev q:ℝ)*(s:ℝ)^q*((hi:ℝ)/(m:ℝ))^(j-q)*
      ‖(peelBinomial m (m-q) (m+1-j):ℂ)‖)*hp
  · rw [peelBinomial_zero (by omega : (m-q)+1 < m+1-j)]
    simp
end EHP
end
section
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
namespace EHP
open Certificates
variable (E : (m : ℕ) → (Fin m → ℂ) → ℝ → Prop)
variable (hRad : ∀ (m : ℕ) (ξ : Fin m → ℂ) (A : ℝ), 0  <  A → (∑ j, ξ j)=0 →
      E m ξ A → (∀ i, ‖ξ i‖ ≤ A) ∧ (∑ i, ‖ξ i‖) ≤ (1000/433)*A)
variable (hPeel : ∀ (m : ℕ), (0  <  m) → ∀ (ξ : Fin (m+1) → ℂ), (∑ j, ξ j)=0 →
      ∀ (i : Fin (m+1)) (A l b s : ℝ), 0  <  A → l*A ≤ ‖ξ i‖ →
      0 ≤ b → b  <  1 → 0 ≤ s → 1 ≤ ((m:ℝ)+1)*(b/(1+(m:ℝ)*b))*l+(1-b)*s →
      E (m+1) ξ A → E m (fun j => ξ (i.succAbove j)+ξ i/(m:ℂ)) (s*A))
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem labeled_centered_coeff {m : ℕ} (hm : 0 < m) (ξ : Fin m → ℂ)
    (hc : ∑ k, ξ k=0) : (labeledPolynomial ξ).coeff (m-1)=0 := by
  have h := Polynomial.prod_X_sub_C_coeff_card_pred (univ : Finset (Fin m)) ξ (by simpa using hm)
  simpa only [labeledPolynomial,card_univ,Fintype.card_fin,hc,neg_zero] using h
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem labeled_leading_coeff {m : ℕ} (ξ : Fin m → ℂ) :
    (labeledPolynomial ξ).coeff m=1 := by
  simpa only [←coeff_natDegree,labeledPolynomial_degree] using (labeledPolynomial_monic ξ).leadingCoeff
include hRad in
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem normalized_maximum_radius {m : ℕ} (hm : 2 ≤ m) (ξ : Fin m → ℂ)
    (hc : ∑ k, ξ k=0) (i : Fin m) (A : ℝ) (hA : 0 < A)
    (hU : E _ ξ A) :
    ‖ξ i‖ ≤ A := (hRad _ ξ A hA hc hU).1 i
include hRad in
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem certify_peeled_quadratic (g : Array ℕ) (h₀ : 1 ≤ peelCap g 0) (h₂ : 1 ≤ peelCap g 2) :
    PeeledCoefficientBounds E 2 g := by
  intro ξ A hA hc hU j hj
  have hr (i : Fin 2) := normalized_maximum_radius E hRad (by decide : 2 ≤ 2) ξ hc i A hA hU
  interval_cases j
  · simpa only [Nat.sub_zero,labeled_leading_coeff,norm_one,pow_zero,mul_one] using
      (show (1:ℝ) ≤ (peelCap g 0:ℝ) by exact_mod_cast h₀)
  · rw [labeled_centered_coeff (by decide : 0 < 2) ξ hc,norm_zero]
    exact mul_nonneg (peelCap_nonneg _ _) (pow_pos hA _).le
  · have hm := labeled_coefficient_mean (by decide : 0 < 2) ξ 2 le_rfl
    have hs : (∑ i, ‖ξ i‖)/(2:ℝ) ≤ A := by
      rw [Fin.sum_univ_two]
      linarith only [hr 0,hr 1]
    norm_num only [Nat.choose_self,Nat.cast_one,one_mul,Nat.cast_ofNat] at hm
    apply (hm.trans (pow_le_pow_left₀ (by positivity) hs 2)).trans
    exact le_mul_of_one_le_left (pow_pos hA _).le (by exact_mod_cast h₂)
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem interval_from_cover (m j : ℕ) (prev curr : Array ℕ) (lo : ℚ)
    (cs : List PeelInterval) (hc : peelCover m j prev curr lo cs=true)
    (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hlo : (lo:ℝ) < r ∨ lo=0) :
    ∃ l : ℚ, ∃ c : PeelInterval, c.valid m j prev curr l ∧ (l:ℝ) ≤ r ∧ r ≤ (c.upper:ℝ) := by
  induction cs generalizing lo with
  | nil =>
    simp only [peelCover,decide_eq_true_eq] at hc
    rcases hlo with hl|hl
    · have ha : (1:ℝ) ≤ (lo:ℝ) := by exact_mod_cast hc
      linarith
    · subst lo; norm_num at hc
  | cons c cs ih =>
    simp only [peelCover,Bool.and_eq_true,decide_eq_true_eq] at hc
    by_cases ht : r ≤ (c.upper:ℝ)
    · refine ⟨lo,c,hc.1,?_,ht⟩
      rcases hlo with hh|rfl
      · exact hh.le
      · simpa using hr₀
    · exact ih c.upper hc.2 (Or.inl (lt_of_not_ge ht))
include hRad hPeel in
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem certify_peeled_row (m : ℕ) (hm : 2 ≤ m) (prev curr : Array ℕ)
    (hprev : PeeledCoefficientBounds E m prev) (h₀ : 1 ≤ peelCap curr 0)
    (proofs : ℕ → PeelCoefficientProof)
    (hcert : ∀ j, 2 ≤ j → j ≤ m+1 → (proofs j).valid m j prev curr) :
    PeeledCoefficientBounds E (m+1) curr := by
  intro ξ A hA hc hU
  have hr := peeled_total_radius E hRad ξ A hA hc hU
  obtain ⟨i,_,hmax⟩ := exists_max_image (univ : Finset (Fin (m+1))) (fun i => ‖ξ i‖)
    (by exact univ_nonempty)
  let r := ‖ξ i‖/A
  have hr₀ : 0 ≤ r := div_nonneg (norm_nonneg _) hA.le
  have hr₁ : r ≤ 1 := (div_le_one hA).mpr (normalized_maximum_radius E hRad (by omega) ξ hc i A hA hU)
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases hz : j=0
    · subst j
      simpa only [Nat.sub_zero,labeled_leading_coeff,norm_one,pow_zero,mul_one] using
        (show (1:ℝ) ≤ (peelCap curr 0:ℝ) by exact_mod_cast h₀)
    by_cases ho : j=1
    · subst j
      rw [labeled_centered_coeff (by omega) ξ hc,norm_zero]
      exact mul_nonneg (peelCap_nonneg _ _) (pow_pos hA _).le
    have hj₂ : 2 ≤ j := by omega
    have hproof := hcert j hj₂ hj
    cases he : proofs j with
    | mean =>
      rw [he] at hproof
      exact (peeled_mean_bound (by omega) ξ A hA hr j hj).trans
        (mul_le_mul_of_nonneg_right ((Rat.cast_le (K:=ℝ)).mpr hproof) (pow_pos hA _).le)
    | intervals cs =>
      rw [he] at hproof
      obtain ⟨lo,c,hval,hl,hu⟩ := interval_from_cover m j prev curr 0 cs hproof r hr₀ hr₁ (Or.inr rfl)
      have hx₀ : (lo:ℝ)*A ≤ ‖ξ i‖ := (le_div_iff₀ hA).mp hl
      have hx₁ : ‖ξ i‖ ≤ (c.upper:ℝ)*A := (div_le_iff₀ hA).mp hu
      have hhi : 0 ≤ c.upper := Rat.cast_nonneg.mp (hr₀.trans hu)
      cases c with
      | newton h =>
        have hn := peeled_newton_bound ξ A hA curr h hhi hc
          (fun k => (hmax k (mem_univ _)).trans hx₁) hr j hj₂ hj
          (fun q hq => ih q hq (by omega))
        exact hn.trans (mul_le_mul_of_nonneg_right
          ((Rat.cast_le (K:=ℝ)).mpr hval.2.2) (pow_pos hA _).le)
      | translated h b s =>
        obtain ⟨_,_,hb,hb₁,hs,hnum,hcap⟩ := hval
        have ht := peeled_translation_bound E hPeel (by omega) ξ hc i A hA hU prev hprev
          lo h b s hx₀ hx₁ hhi hb hb₁ hs hnum j hj
        exact ht.trans (mul_le_mul_of_nonneg_right
          ((Rat.cast_le (K:=ℝ)).mpr hcap) (pow_pos hA _).le)
end EHP
end
section
namespace EHP.Certificates
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def markedMeanCap (k : ℕ) (lo hi : ℚ) : ℕ → ℚ
  | 0 => 1
  | j+1 =>
    let u := (1000/433-lo)/(k:ℚ)
    (Nat.fast_choose k (j+1):ℚ)*u^(j+1) + hi*(Nat.fast_choose k j:ℚ)*u^j
end EHP.Certificates
end
section
noncomputable section
open Polynomial Finset
open EHP.Certificates
namespace EHP
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem marked_root_coefficient_mean {k : ℕ} (hk : 0 < k) (ξ : Fin (k+1) → ℂ)
    (i : Fin (k+1)) (A : ℝ) (hA : 0 < A)
    (hr : (∑ j, ‖ξ j‖) ≤ (1000/433)*A) (lo hi : ℚ)
    (hl : (lo:ℝ)*A ≤ ‖ξ i‖) (hh : ‖ξ i‖ ≤ (hi:ℝ)*A)
    (j : ℕ) (hj : j ≤ k+1) :
    ‖(labeledPolynomial ξ).coeff (k+1-j)‖ ≤ (markedMeanCap k lo hi j:ℝ)*A^j := by
  let η : Fin k → ℂ := fun t => ξ (i.succAbove t)
  let J := labeledPolynomial η
  have hfac : labeledPolynomial ξ = (X-C (ξ i))*J :=
    Fin.prod_univ_succAbove (fun t => X-C (ξ t)) i
  have hsum : (∑ t, ‖η t‖) ≤ (1000/433-(lo:ℝ))*A := by
    rw [Fin.sum_univ_succAbove (fun t => ‖ξ t‖) i] at hr
    dsimp only [η]
    linarith only [hr,hl]
  let u := (1000/433-(lo:ℝ))/(k:ℝ)
  have hmean : (∑ t, ‖η t‖)/(k:ℝ) ≤ u*A := by
    convert div_le_div_of_nonneg_right hsum (Nat.cast_nonneg k : (0:ℝ) ≤ k) using 1 <;> first | rfl | ring
  have hJ (s : ℕ) (hs : s ≤ k) :
      ‖J.coeff (k-s)‖ ≤ (k.choose s:ℝ)*(u*A)^s :=
    (labeled_coefficient_mean hk η s hs).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmean _) (by positivity))
  cases j with
  | zero =>
    have hlead : (labeledPolynomial ξ).coeff (k+1) = 1 := by
      simpa only [labeledPolynomial_degree] using (labeledPolynomial_monic ξ).coeff_natDegree
    simp [hlead, markedMeanCap]
  | succ j =>
    have hjk : j ≤ k := by omega
    have hprod := mul_le_mul hh (hJ j hjk) (norm_nonneg _)
      ((norm_nonneg (ξ i)).trans hh)
    rw [hfac, sub_mul, coeff_sub, coeff_C_mul, Nat.add_sub_add_right]
    simp only [markedMeanCap, ←Nat.choose_eq_fast_choose, Rat.cast_add,
      Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_div, Rat.cast_sub, Rat.cast_ofNat]
    change _ ≤ ((k.choose (j+1):ℝ)*u^(j+1)+(hi:ℝ)*k.choose j*u^j)*A^(j+1)
    by_cases hstep : j < k
    · have hd : k-j=(k-(j+1))+1 := by omega
      have hX : (X*J).coeff (k-j) = J.coeff (k-(j+1)) := by
        rw [hd,coeff_X_mul]
      rw [hX]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      apply (add_le_add (hJ (j+1) (by omega)) hprod).trans_eq
      rw [mul_pow,mul_pow,pow_succ A]
      ring
    · have heq : j=k := by omega
      subst j
      rw [Nat.sub_self,coeff_X_mul_zero,zero_sub,norm_neg,norm_mul]
      rw [Nat.sub_self] at hprod
      apply hprod.trans_eq
      rw [Nat.choose_eq_zero_of_lt (by omega : k < k+1),Nat.cast_zero,zero_mul,zero_add,mul_pow,pow_succ A]
      ring
end EHP
end
section
namespace EHP.Certificates.PeeledRoots
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def caps2 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 100000000000000000000000000000000000000000000000000]
end EHP.Certificates.PeeledRoots
end
section
namespace EHP.Certificates.PeeledRoots
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def caps3 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 104151916503906250000000000000000000000000000000000, 45621813707804698721893346656983290717381254387909]
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def cover3 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (115/128), .translated (29/32) (1/2) (167/256), .translated (117/128) (1/2) (41/64), .translated (59/64) (1/2) (161/256), .translated (15/16) (1/2) (79/128), .translated (61/64) (1/2) (19/32), .translated (125/128) (3/4) (91/160), .translated (1) (3/4) (31/64)]
  | 3 => .mean
  | _ => .mean
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert3_2 : (cover3 2).valid 2 2 caps2 caps3 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert3_3 : (cover3 3).valid 2 3 caps2 caps3 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem checked3 (j : ℕ) (hl : 2 ≤ j) (hh : j ≤ 3) :
    (cover3 j).valid 2 j caps2 caps3 := by
  interval_cases j
  · exact cert3_2
  · exact cert3_3
end EHP.Certificates.PeeledRoots
end
section
namespace EHP.Certificates.PeeledRoots
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def caps4 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 94088894128799438476562500000000000000000000000000, 55807261051587915851271372362711073250297864023317, 11112414929549715515761406247641354371475298322690]
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def cover4 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (13/16), .translated (105/128) (1/3) (11/16), .translated (53/64) (1/3) (87/128), .translated (107/128) (1/3) (43/64), .translated (109/128) (1/2) (53/80), .translated (7/8) (1/2) (51/80), .translated (117/128) (1/2) (3/5), .translated (125/128) (1/2) (43/80), .translated (1) (3/4) (41/104)]
  | 3 => .intervals [.newton (27/32), .translated (109/128) (1/2) (13/20), .translated (111/128) (1/2) (51/80), .translated (115/128) (1/2) (49/80), .translated (123/128) (1/2) (9/16), .translated (1) (2/3) (7/16)]
  | 4 => .mean
  | _ => .mean
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert4_2 : (cover4 2).valid 3 2 caps3 caps4 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert4_3 : (cover4 3).valid 3 3 caps3 caps4 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert4_4 : (cover4 4).valid 3 4 caps3 caps4 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem checked4 (j : ℕ) (hl : 2 ≤ j) (hh : j ≤ 4) :
    (cover4 j).valid 3 j caps3 caps4 := by
  interval_cases j
  · exact cert4_2
  · exact cert4_3
  · exact cert4_4
end EHP.Certificates.PeeledRoots
end
section
namespace EHP.Certificates.PeeledRoots
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def caps5 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 83736082063114736229181289672851562500000000000000, 49847726917340261739799846035411855273287143956890, 22758225775717817376279359995169493752781410964870, 2102376515077858418132042493780091801642624569503]
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def cover5 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (23/32), .translated (93/128) (1/4) (47/64), .translated (47/64) (1/4) (559/768), .translated (95/128) (1/4) (277/384), .translated (3/4) (1/4) (183/256), .translated (97/128) (1/4) (17/24), .translated (99/128) (1/4) (539/768), .translated (101/128) (1/4) (529/768), .translated (103/128) (1/4) (173/256), .translated (53/64) (1/2) (253/384), .translated (111/128) (1/2) (119/192), .translated (119/128) (1/2) (71/128), .translated (1) (1/2) (173/384)]
  | 3 => .intervals [.newton (103/128), .translated (13/16) (1/2) (253/384), .translated (107/128) (1/2) (31/48), .translated (113/128) (1/2) (233/384), .translated (31/32) (1/2) (203/384), .translated (1) (3/4) (47/128)]
  | 4 => .mean
  | 5 => .mean
  | _ => .mean
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert5_2 : (cover5 2).valid 4 2 caps4 caps5 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert5_3 : (cover5 3).valid 4 3 caps4 caps5 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert5_4 : (cover5 4).valid 4 4 caps4 caps5 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert5_5 : (cover5 5).valid 4 5 caps4 caps5 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem checked5 (j : ℕ) (hl : 2 ≤ j) (hh : j ≤ 5) :
    (cover5 j).valid 4 j caps4 caps5 := by
  interval_cases j
  · exact cert5_2
  · exact cert5_3
  · exact cert5_4
  · exact cert5_5
end EHP.Certificates.PeeledRoots
end
section
namespace EHP.Certificates.PeeledRoots
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def caps6 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 74090472148133116723239467835720674491222993827161, 40638419276847575057736720554272517321016166281756, 31228988387079123992321769946018896179682612356782, 5069387816063508917177957402054619506275618657174, 325210919685880736282907197976303535172929090145]
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def cover6 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (41/64), .translated (83/128) (1/4) (55/72), .translated (21/32) (1/4) (109/144), .translated (85/128) (1/4) (3/4), .translated (87/128) (1/4) (107/144), .translated (89/128) (1/4) (35/48), .translated (23/32) (1/4) (103/144), .translated (95/128) (1/4) (25/36), .translated (99/128) (1/4) (97/144), .translated (13/16) (2/5) (61/96), .translated (111/128) (2/5) (7/12), .translated (119/128) (2/5) (49/96), .translated (1) (1/2) (13/32)]
  | 3 => .intervals [.newton (93/128), .translated (47/64) (1/4) (11/16), .translated (95/128) (1/4) (49/72), .translated (3/4) (1/4) (97/144), .translated (49/64) (2/5) (2/3), .translated (101/128) (2/5) (31/48), .translated (53/64) (2/5) (59/96), .translated (113/128) (2/5) (9/16), .translated (121/128) (1/2) (109/224), .translated (1) (3/5) (191/512)]
  | 4 => .intervals [.newton (67/128), .translated (17/32) (1/5) (439/512), .translated (69/128) (1/5) (109/128), .translated (71/128) (1/5) (433/512), .translated (37/64) (1/5) (427/512), .translated (39/64) (1/5) (209/256), .translated (21/32) (1/4) (19/24), .translated (95/128) (1/4) (3/4), .translated (7/8) (1/4) (97/144), .translated (1) (2/5) (1/2)]
  | 5 => .mean
  | 6 => .mean
  | _ => .mean
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert6_2 : (cover6 2).valid 5 2 caps5 caps6 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert6_3 : (cover6 3).valid 5 3 caps5 caps6 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert6_4 : (cover6 4).valid 5 4 caps5 caps6 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert6_5 : (cover6 5).valid 5 5 caps5 caps6 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert6_6 : (cover6 6).valid 5 6 caps5 caps6 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem checked6 (j : ℕ) (hl : 2 ≤ j) (hh : j ≤ 6) :
    (cover6 j).valid 5 j caps5 caps6 := by
  interval_cases j
  · exact cert6_2
  · exact cert6_3
  · exact cert6_4
  · exact cert6_5
  · exact cert6_6
end EHP.Certificates.PeeledRoots
end
section
namespace EHP.Certificates.PeeledRoots
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def caps7 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 66758083140877598152424942263279445727482678983834, 33898976762156075851216985026928611066394216310006, 29133093418824321026833574236355199505037628874228, 8208987850418543386084089287458709138025658200371, 902781023910540348189166313368383277029105707728, 42549890366712558240522520307695870152665584566]
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def cover7 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (37/64), .translated (75/128) (1/4) (127/160), .translated (19/32) (1/4) (151/192), .translated (39/64) (1/4) (187/240), .translated (81/128) (1/4) (367/480), .translated (85/128) (1/4) (713/960), .translated (45/64) (1/4) (137/192), .translated (95/128) (1/4) (65/96), .translated (101/128) (1/3) (487/768), .translated (27/32) (1/3) (445/768), .translated (57/64) (1/3) (33/64), .translated (121/128) (1/2) (113/256), .translated (127/128) (1/2) (177/512), .translated (1) (3/4) (149/704)]
  | 3 => .intervals [.newton (21/32), .translated (43/64) (1/4) (173/240), .translated (89/128) (1/4) (113/160), .translated (93/128) (1/4) (219/320), .translated (49/64) (1/3) (167/256), .translated (13/16) (1/3) (233/384), .translated (55/64) (1/3) (53/96), .translated (57/64) (1/2) (127/256), .translated (59/64) (1/2) (113/256), .translated (121/128) (1/2) (99/256), .translated (123/128) (1/2) (177/512), .translated (125/128) (2/3) (99/320), .translated (63/64) (2/3) (17/64), .translated (127/128) (3/4) (85/352), .translated (1) (3/4) (149/704)]
  | 4 => .intervals [.newton (17/32), .translated (69/128) (1/6) (53/64), .translated (71/128) (1/6) (1053/1280), .translated (37/64) (1/6) (1039/1280), .translated (5/8) (1/4) (127/160), .translated (23/32) (1/4) (3/4), .translated (113/128) (1/3) (127/192), .translated (1) (1/2) (233/512)]
  | 5 => .mean
  | 6 => .mean
  | 7 => .mean
  | _ => .mean
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert7_2 : (cover7 2).valid 6 2 caps6 caps7 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert7_3 : (cover7 3).valid 6 3 caps6 caps7 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert7_4 : (cover7 4).valid 6 4 caps6 caps7 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert7_5 : (cover7 5).valid 6 5 caps6 caps7 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert7_6 : (cover7 6).valid 6 6 caps6 caps7 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert7_7 : (cover7 7).valid 6 7 caps6 caps7 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem checked7 (j : ℕ) (hl : 2 ≤ j) (hh : j ≤ 7) :
    (cover7 j).valid 6 j caps6 caps7 := by
  interval_cases j
  · exact cert7_2
  · exact cert7_3
  · exact cert7_4
  · exact cert7_5
  · exact cert7_6
  · exact cert7_7
end EHP.Certificates.PeeledRoots
end
section
namespace EHP.Certificates.PeeledRoots
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def caps8 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 60764818713481381053191099380475823893837750650684, 33574136249354476240717284357847895830460923357394, 25000041220995293863100602809967543387871804149070, 11227901920734412328280866589706911172102639760224, 1620655589020556052003589288352614199206501120125, 133673341225713960079477836386721725437685674706, 4823662717440601908179771809567036859038888378]
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def cover8 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (67/128), .translated (17/32) (1/7) (157/192), .translated (69/128) (1/7) (13/16), .translated (35/64) (1/7) (155/192), .translated (71/128) (1/7) (77/96), .translated (9/16) (1/4) (35/44), .translated (37/64) (1/4) (26/33), .translated (77/128) (1/4) (17/22), .translated (81/128) (1/4) (3/4), .translated (43/64) (1/4) (95/132), .translated (23/32) (1/4) (15/22), .translated (49/64) (2/7) (19/30), .translated (13/16) (2/7) (7/12), .translated (109/128) (3/7) (17/32), .translated (57/64) (3/7) (121/256), .translated (59/64) (3/7) (53/128), .translated (61/64) (1/2) (13/36), .translated (125/128) (4/7) (3/10), .translated (127/128) (5/7) (47/192), .translated (1) (3/4) (19/100)]
  | 3 => .intervals [.newton (21/32), .translated (49/64) (1/4) (23/33), .translated (55/64) (2/7) (7/12), .translated (119/128) (3/7) (59/128), .translated (31/32) (1/2) (25/72), .translated (63/64) (4/7) (4/15), .translated (127/128) (5/7) (7/32), .translated (1) (3/4) (19/100)]
  | 4 => .intervals [.newton (1/2), .translated (65/128) (1/7) (5/6), .translated (33/64) (1/7) (53/64), .translated (17/32) (1/7) (79/96), .translated (71/128) (1/7) (13/16), .translated (19/32) (1/4) (35/44), .translated (87/128) (1/4) (25/33), .translated (107/128) (1/4) (89/132), .translated (1) (3/7) (127/256)]
  | 5 => .mean
  | 6 => .mean
  | 7 => .mean
  | 8 => .mean
  | _ => .mean
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert8_2 : (cover8 2).valid 7 2 caps7 caps8 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert8_3 : (cover8 3).valid 7 3 caps7 caps8 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert8_4 : (cover8 4).valid 7 4 caps7 caps8 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert8_5 : (cover8 5).valid 7 5 caps7 caps8 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert8_6 : (cover8 6).valid 7 6 caps7 caps8 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert8_7 : (cover8 7).valid 7 7 caps7 caps8 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert8_8 : (cover8 8).valid 7 8 caps7 caps8 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem checked8 (j : ℕ) (hl : 2 ≤ j) (hh : j ≤ 8) :
    (cover8 j).valid 7 j caps7 caps8 := by
  interval_cases j
  · exact cert8_2
  · exact cert8_3
  · exact cert8_4
  · exact cert8_5
  · exact cert8_6
  · exact cert8_7
  · exact cert8_8
end EHP.Certificates.PeeledRoots
end
section
namespace EHP.Certificates.PeeledRoots
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def caps9 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 58068442544233535679162991473283955064484828353425, 33440921098100251151224968103506196034479745845224, 21662393221591783977833517467148876406742068874520, 11747964616750519698130855069465407050105923850506, 2398263243115630779501932916763522366378143742960, 263748294634953346475523250496373294443873720770, 16919957315560260872178807447804291406458411649, 482421159169739140426504931081010789110096418]
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def cover9 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (1/2), .translated (35/64) (1/8) (23/28), .translated (77/128) (1/4) (151/192), .translated (43/64) (1/4) (281/384), .translated (95/128) (1/4) (127/192), .translated (103/128) (1/4) (227/384), .translated (55/64) (3/8) (263/512), .translated (29/32) (3/8) (563/1280), .translated (15/16) (1/2) (59/160), .translated (123/128) (1/2) (5/16), .translated (125/128) (5/8) (203/768), .translated (63/64) (5/8) (173/768), .translated (127/128) (3/4) (13/64), .translated (1) (3/4) (155/896)]
  | 3 => .intervals [.newton (21/32), .translated (103/128) (1/4) (65/96), .translated (117/128) (3/8) (263/512), .translated (31/32) (1/2) (227/640), .translated (63/64) (5/8) (47/192), .translated (127/128) (3/4) (13/64), .translated (1) (3/4) (155/896)]
  | 4 => .intervals [.newton (15/32), .translated (61/128) (1/8) (377/448), .translated (31/64) (1/8) (1499/1792), .translated (1/2) (1/8) (745/896), .translated (67/128) (1/8) (23/28), .translated (9/16) (1/8) (1445/1792), .translated (81/128) (1/4) (37/48), .translated (49/64) (1/4) (269/384), .translated (61/64) (3/8) (145/256), .translated (1) (5/8) (109/384)]
  | 5 => .intervals [.newton (51/128), .translated (13/32) (1/8) (227/256), .translated (53/128) (1/8) (395/448), .translated (55/128) (1/8) (1571/1792), .translated (29/64) (1/8) (1553/1792), .translated (63/128) (1/8) (109/128), .translated (35/64) (1/8) (1481/1792), .translated (41/64) (1/4) (151/192), .translated (53/64) (1/4) (133/192), .translated (1) (3/8) (617/1280)]
  | 6 => .mean
  | 7 => .mean
  | 8 => .mean
  | 9 => .mean
  | _ => .mean
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert9_2 : (cover9 2).valid 8 2 caps8 caps9 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert9_3 : (cover9 3).valid 8 3 caps8 caps9 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert9_4 : (cover9 4).valid 8 4 caps8 caps9 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert9_5 : (cover9 5).valid 8 5 caps8 caps9 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert9_6 : (cover9 6).valid 8 6 caps8 caps9 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert9_7 : (cover9 7).valid 8 7 caps8 caps9 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert9_8 : (cover9 8).valid 8 8 caps8 caps9 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert9_9 : (cover9 9).valid 8 9 caps8 caps9 := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem checked9 (j : ℕ) (hl : 2 ≤ j) (hh : j ≤ 9) :
    (cover9 j).valid 8 j caps8 caps9 := by
  interval_cases j
  · exact cert9_2
  · exact cert9_3
  · exact cert9_4
  · exact cert9_5
  · exact cert9_6
  · exact cert9_7
  · exact cert9_8
  · exact cert9_9
end EHP.Certificates.PeeledRoots
end
namespace EHP.Certificates.PeeledRoots
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def caps10 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 57026903793506587058717635862995055794077415110345, 33383654992370203150100466285725948449717528105715, 19239777048013355564774229613198808839439300872273, 11015917678748892598773079365521508232231848691650, 3186338540461534842723216828044307724775917722255, 420499972347282724212895655301129359917640082119, 36417434094741575422594889315917669738825642216, 1868998413894871717864762089603164985313094289, 43163935655770709419509517080904503125013725]
end
end EHP.Certificates.PeeledRoots
namespace EHP.Certificates.PeeledRoots
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def caps11 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 56248744976305252016609182254950981666000656119124, 33357923477568363136962108849694758274355278652402, 17404461619003541078735386951958367649540493465169, 10000122761637140480000026230766183881269756945886, 3946612078573503113620393498835031449858266773733, 593403179945938531347347981950846400318194070257, 62293006502827895375535165016884988486058583903, 4359507768411218096125352720056336236689662251, 183057223111955410292897447829365367906347355, 3493925202068127618057707095019666136818800]
end
end EHP.Certificates.PeeledRoots
namespace EHP.Certificates.PeeledRoots
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def caps12 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 55624642596782717576531393590498516877351187550115, 33342716576441604704016484057160021650373055323126, 15948987232355007995530613332293905656326546209184, 9050217186413516400862976533274336466153883680176, 3957328187704085326613971594009477299294604482885, 774535244632943439472859233055572795951693127510, 93164843705848662369233452782858544547692110219, 7968937105966013375180348369075232618911308718, 460100294801732873855678312302265162754694499, 16099807362367306104544695650579647377517479, 258208355182950123565317802966699502462110]
end
end EHP.Certificates.PeeledRoots
namespace EHP.Certificates.PeeledRoots
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def cover10 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (63/128), .translated (73/128) (2/9) (183/224), .translated (85/128) (2/9) (499/672), .translated (97/128) (1/4) (407/624), .translated (107/128) (1/3) (283/512), .translated (115/128) (1/3) (233/512), .translated (15/16) (4/9) (29/80), .translated (123/128) (1/2) (13/44), .translated (125/128) (5/9) (127/512), .translated (63/64) (5/9) (331/1536), .translated (127/128) (3/4) (47/248), .translated (1) (7/9) (163/1024)]
  | 3 => .intervals [.newton (21/32), .translated (53/64) (1/4) (103/156), .translated (15/16) (1/3) (119/256), .translated (63/64) (1/2) (13/44), .translated (127/128) (3/4) (47/248), .translated (1) (7/9) (163/1024)]
  | 4 => .intervals [.newton (7/16), .translated (57/128) (1/9) (109/128), .translated (29/64) (1/9) (867/1024), .translated (15/32) (1/9) (431/512), .translated (63/128) (1/9) (213/256), .translated (67/128) (2/9) (183/224), .translated (75/128) (2/9) (529/672), .translated (89/128) (2/9) (163/224), .translated (109/128) (1/4) (129/208), .translated (1) (1/3) (223/512)]
  | 5 => .intervals [.newton (49/128), .translated (25/64) (1/9) (907/1024), .translated (51/128) (1/9) (451/512), .translated (53/128) (1/9) (897/1024), .translated (7/16) (1/9) (887/1024), .translated (61/128) (1/9) (109/128), .translated (17/32) (1/9) (847/1024), .translated (41/64) (2/9) (131/168), .translated (27/32) (2/9) (227/336), .translated (1) (1/3) (57/128)]
  | 6 => .mean
  | 7 => .mean
  | 8 => .mean
  | 9 => .mean
  | 10 => .mean
  | _ => .mean

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert10_2 : (cover10 2).valid 9 2 caps9 caps10 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert10_3 : (cover10 3).valid 9 3 caps9 caps10 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert10_4 : (cover10 4).valid 9 4 caps9 caps10 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert10_5 : (cover10 5).valid 9 5 caps9 caps10 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert10_6 : (cover10 6).valid 9 6 caps9 caps10 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert10_7 : (cover10 7).valid 9 7 caps9 caps10 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert10_8 : (cover10 8).valid 9 8 caps9 caps10 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert10_9 : (cover10 9).valid 9 9 caps9 caps10 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert10_10 : (cover10 10).valid 9 10 caps9 caps10 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem checked10 (j : ℕ) (hl : 2 ≤ j) (hh : j ≤ 10) :
    (cover10 j).valid 9 j caps9 caps10 := by
  interval_cases j
  · exact cert10_2
  · exact cert10_3
  · exact cert10_4
  · exact cert10_5
  · exact cert10_6
  · exact cert10_7
  · exact cert10_8
  · exact cert10_9
  · exact cert10_10

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def cover11 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (31/64), .translated (153/256) (3/20) (205/256), .translated (183/256) (1/5) (719/1024), .translated (209/256) (1/4) (599/1024), .translated (57/64) (7/20) (119/256), .translated (241/256) (2/5) (185/512), .translated (31/32) (1/2) (281/1024), .translated (63/64) (3/5) (111/512), .translated (127/128) (7/10) (45/256), .translated (255/256) (3/4) (19/128), .translated (1) (4/5) (67/512)]
  | 3 => .intervals [.newton (21/32), .translated (217/256) (1/4) (331/512), .translated (61/64) (7/20) (433/1024), .translated (253/256) (11/20) (257/1024), .translated (255/256) (7/10) (167/1024), .translated (1) (4/5) (67/512)]
  | 4 => .intervals [.newton (105/256), .translated (27/64) (3/20) (879/1024), .translated (57/128) (3/20) (435/512), .translated (31/64) (3/20) (851/1024), .translated (35/64) (3/20) (205/256), .translated (165/256) (1/5) (767/1024), .translated (25/32) (1/4) (337/512), .translated (121/128) (3/10) (65/128), .translated (1) (1/2) (137/512)]
  | 5 => .intervals [.newton (47/128), .translated (3/8) (1/10) (227/256), .translated (99/256) (1/10) (113/128), .translated (13/32) (1/10) (7/8), .translated (113/256) (3/20) (441/512), .translated (65/128) (3/20) (3415/4096), .translated (79/128) (3/20) (801/1024), .translated (51/64) (1/5) (701/1024), .translated (1) (3/10) (251/512)]
  | 6 => .intervals [.newton (39/128), .translated (5/16) (1/10) (3789/4096), .translated (83/256) (1/10) (3769/4096), .translated (87/256) (1/10) (935/1024), .translated (23/64) (1/10) (463/512), .translated (99/256) (1/10) (913/1024), .translated (109/256) (1/10) (7/8), .translated (125/256) (3/20) (867/1024), .translated (151/256) (3/20) (817/1024), .translated (49/64) (1/5) (727/1024), .translated (1) (3/10) (539/1024)]
  | 7 => .mean
  | 8 => .mean
  | 9 => .mean
  | 10 => .mean
  | 11 => .mean
  | _ => .mean

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert11_2 : (cover11 2).valid 10 2 caps10 caps11 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert11_3 : (cover11 3).valid 10 3 caps10 caps11 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert11_4 : (cover11 4).valid 10 4 caps10 caps11 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert11_5 : (cover11 5).valid 10 5 caps10 caps11 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert11_6 : (cover11 6).valid 10 6 caps10 caps11 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert11_7 : (cover11 7).valid 10 7 caps10 caps11 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert11_8 : (cover11 8).valid 10 8 caps10 caps11 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert11_9 : (cover11 9).valid 10 9 caps10 caps11 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert11_10 : (cover11 10).valid 10 10 caps10 caps11 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert11_11 : (cover11 11).valid 10 11 caps10 caps11 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem checked11 (j : ℕ) (hl : 2 ≤ j) (hh : j ≤ 11) :
    (cover11 j).valid 10 j caps10 caps11 := by
  interval_cases j
  · exact cert11_2
  · exact cert11_3
  · exact cert11_4
  · exact cert11_5
  · exact cert11_6
  · exact cert11_7
  · exact cert11_8
  · exact cert11_9
  · exact cert11_10
  · exact cert11_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def cover12 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (123/256), .translated (155/256) (3/22) (813/1024), .translated (187/256) (5/22) (175/256), .translated (107/128) (3/11) (567/1024), .translated (233/256) (4/11) (109/256), .translated (245/256) (5/11) (81/256), .translated (251/256) (6/11) (237/1024), .translated (127/128) (7/11) (181/1024), .translated (255/256) (17/22) (143/1024), .translated (1) (9/11) (31/256)]
  | 3 => .intervals [.newton (21/32), .translated (221/256) (5/22) (81/128), .translated (247/256) (4/11) (397/1024), .translated (127/128) (13/22) (55/256), .translated (255/256) (17/22) (143/1024), .translated (1) (9/11) (31/256)]
  | 4 => .intervals [.newton (99/256), .translated (103/256) (3/22) (443/512), .translated (55/128) (3/22) (1747/2048), .translated (121/256) (3/22) (853/1024), .translated (69/128) (3/22) (819/1024), .translated (163/256) (2/11) (761/1024), .translated (49/64) (5/22) (167/256), .translated (117/128) (3/11) (263/512), .translated (1) (5/11) (159/512)]
  | 5 => .intervals [.newton (11/32), .translated (89/256) (1/11) (229/256), .translated (91/256) (1/11) (913/1024), .translated (47/128) (1/11) (227/256), .translated (99/256) (3/22) (901/1024), .translated (27/64) (3/22) (443/512), .translated (31/64) (3/22) (1717/2048), .translated (37/64) (3/22) (405/512), .translated (93/128) (2/11) (363/512), .translated (123/128) (3/11) (571/1024), .translated (1) (6/11) (229/1024)]
  | 6 => .intervals [.newton (5/16), .translated (81/256) (1/11) (935/1024), .translated (83/256) (1/11) (233/256), .translated (43/128) (1/11) (29/32), .translated (91/256) (1/11) (115/128), .translated (99/256) (1/11) (227/256), .translated (113/256) (3/22) (443/512), .translated (137/256) (3/22) (211/256), .translated (89/128) (2/11) (765/1024), .translated (251/256) (3/11) (607/1024), .translated (1) (7/11) (181/1024)]
  | 7 => .mean
  | 8 => .mean
  | 9 => .mean
  | 10 => .mean
  | 11 => .mean
  | 12 => .mean
  | _ => .mean

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert12_2 : (cover12 2).valid 11 2 caps11 caps12 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert12_3 : (cover12 3).valid 11 3 caps11 caps12 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert12_4 : (cover12 4).valid 11 4 caps11 caps12 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert12_5 : (cover12 5).valid 11 5 caps11 caps12 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert12_6 : (cover12 6).valid 11 6 caps11 caps12 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert12_7 : (cover12 7).valid 11 7 caps11 caps12 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert12_8 : (cover12 8).valid 11 8 caps11 caps12 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert12_9 : (cover12 9).valid 11 9 caps11 caps12 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert12_10 : (cover12 10).valid 11 10 caps11 caps12 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert12_11 : (cover12 11).valid 11 11 caps11 caps12 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem cert12_12 : (cover12 12).valid 11 12 caps11 caps12 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem checked12 (j : ℕ) (hl : 2 ≤ j) (hh : j ≤ 12) :
    (cover12 j).valid 11 j caps11 caps12 := by
  interval_cases j
  · exact cert12_2
  · exact cert12_3
  · exact cert12_4
  · exact cert12_5
  · exact cert12_6
  · exact cert12_7
  · exact cert12_8
  · exact cert12_9
  · exact cert12_10
  · exact cert12_11
  · exact cert12_12
end
end EHP.Certificates.PeeledRoots
namespace EHP.Certificates.PeeledRoots
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def caps13 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 55113514602080285569554779481513720583410103720857, 33333709060588122309981663768298538034756190780175, 14706193838345847361515028589982017800956784443213, 8257385961823884940241463944655348979261705225584, 3686517518693970996869798035887280424203799351360, 958293501114320033451054766888936968314685935016, 127681670960337542207903903920181688796591659489, 12601574283999283690403259304019037207772414628, 895475166743598059364239424694904047452294520, 43386125425649545019989313039369371959445139, 1284601333145305413039299847201082843591081, 17554714365788504762962404132460784721854]
end
end EHP.Certificates.PeeledRoots
namespace EHP.Certificates.PeeledRoots
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def caps14 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 54687392233035332056783622751968510818899768129600, 33328376069970167372857575536908828465628030017983, 13656440993135509524652829287441548699360168510884, 7548247819300415959910094209941290832360543824050, 3330694883784037147044125411033402303523458299244, 1137811335854266456246297129639758424772482251253, 164675077288897296163973740726053048277763566133, 18110093180347222716812244663593208872513314213, 1493739127379348623953500879544144578729240698, 89603738782840864038481202096166556415778813, 3695304304802081162919878014523530040241621, 93782308575541993323347918039832754872513, 1105037335338902687978365438561445478538]
end
end EHP.Certificates.PeeledRoots
namespace EHP.Certificates.PeeledRoots
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def caps15 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 54326805647381926471403329234043610841959588701996, 33325280274376641501536793051229336205075378445384, 12768571621798636037063181464547418008234188045862, 6937178317147449886810180032512409766640942391910, 2993787242354185362572093134411126847258021146867, 1143180462256463112293630625547085609545049482877, 203196071839704251344361180929296456911892868502, 24332777399331618499880733324866567417385169439, 2247831630423244203222238644329475050104865538, 157312032362183791953407421396142140814953149, 8073494090951182548288807872524615900177221, 286853582908196217739875923699577754491996, 6309327678614235516108565351359897822325, 64760869167197695828674009251833695893]
end
end EHP.Certificates.PeeledRoots
namespace EHP.Certificates.PeeledRoots
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def caps16 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 54017792254963197254932646415103353836444236106443, 33323573791931469996769784532210543948120005677803, 12012534883363515357393743784155944828631788784448, 6418343122221161674091864361778805153595220342032, 2700029022021154385914470007378349962334769590050, 1065964176695761001276279533145446823758214147714, 242502106146330259993256496832530329593087864894, 31113947414207115729183538213052390248022564139, 3143730252590210884877089600048596012357938063, 247511829670654856567060382115940269711154057, 14885959732886767258892680795079163642173912, 661128074830643420629449315823377315783173, 20448946557364836913233544493052333670298, 393551704337275537206188308180375936688, 3550372621402962048987697641638784071]
end
end EHP.Certificates.PeeledRoots
namespace EHP.Certificates.PeeledRoots
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def caps17 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 53750080928153775296452194998940489841537388825398, 33322741257448684276593578014668246277789122563949, 11363236515664537246147849692508977582630005601742, 5979614243170841252203822987475496435709784971793, 2426467026075059411709976145252485770045375709621, 968652705904498501294947853801882688926479524313, 281414627753825579576875948894187974360102340576, 38313656322983185512206942978373635927541489654, 4163962105472972206190131012457398280401194366, 359977457834419797746488459907890330646878025, 24451668104498016420764057866315061176937782, 1277610070982099862098798128719711012139749, 49589926484448924334768107156236963616735, 1347369283642138957608153977889878103974, 22880201121487212294663666245922396821, 182841215000257416229122212023001965]
end
end EHP.Certificates.PeeledRoots
section
namespace EHP.Certificates.PeeledRoots
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def peeledRow : ℕ → Array ℕ
  | 2 => caps2
  | 3 => caps3
  | 4 => caps4
  | 5 => caps5
  | 6 => caps6
  | 7 => caps7
  | 8 => caps8
  | 9 => caps9
  | 10 => caps10
  | 11 => caps11
  | 12 => caps12
  | 13 => caps13
  | 14 => caps14
  | 15 => caps15
  | 16 => caps16
  | 17 => caps17
  | _ => #[]
end EHP.Certificates.PeeledRoots
end
section
open Finset
namespace EHP.Certificates
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def samplingPiLower : ℚ := 31415926/10000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def samplingPiUpper : ℚ := 31415927/10000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def samplingAngleUpper (k : ℕ) : ℚ := samplingPiUpper/(2*(k:ℚ))
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def samplingSinLower (k : ℕ) : ℚ :=
  samplingPiLower/(2*(k:ℚ))-(samplingAngleUpper k)^3/6
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def samplingCosLower (k : ℕ) : ℚ := 1-(samplingAngleUpper k)^2/2
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def samplingUpper (n k : ℕ) : ℚ :=
  2*samplingPiUpper*((n-k:ℕ):ℚ)*
    (1/((k:ℚ)*samplingSinLower k)-2/samplingPiUpper+
    4*(2/samplingPiLower-samplingCosLower k/((k:ℚ)*samplingAngleUpper k))/
      (2*(n:ℚ)-1)*(95/117:ℚ)^n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def descentEntry (bounds : Array ℕ) (j : ℕ) : ℚ := (bounds[j]?.getD 0:ℚ)/100000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def descentChooseRatio (n m j : ℕ) : ℚ :=
  (Nat.fast_choose n j:ℚ)/(Nat.fast_choose m j:ℚ)
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def descentPowerBound (m h : ℕ) : ℚ :=
  if h=1 then 0 else 1+(1000/433-1)*((1000/433+1)/((m:ℚ)-1))^(h-1)
structure DerivativeDescentStep where
  k : ℕ
  radius : ℚ
  energyScale : ℚ
  sample : ℚ
  unitCoefficients : Array ℕ
  after : Array ℕ
namespace DerivativeDescentStep
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def unit (s : DerivativeDescentStep) (j : ℕ) : ℚ :=
  (s.unitCoefficients[j]?.getD 0:ℚ) / 10^50
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def rootTerm (s : DerivativeDescentStep) (n : ℕ) (old : Array ℕ) (j : ℕ)
    (line : ℚ := 49/60) : ℚ :=
  let fresh := s.unit j*((line/s.radius+s.sample)/(913/500))^j
  if 2 ≤ j ∧ j < old.size then
    min (descentEntry old j / descentChooseRatio n (n-s.k) j / s.radius^j) fresh
  else fresh
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def nextCap (s : DerivativeDescentStep) (n : ℕ) (old : Array ℕ) (j : ℕ) : ℚ :=
  let fresh := descentChooseRatio n (n-s.k) j*s.unit j*s.energyScale^j
  if 2 ≤ j ∧ j < old.size then min (descentEntry old j) fresh else fresh
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def valid (s : DerivativeDescentStep) (n : ℕ) (old : Array ℕ) (line : ℚ := 49/60) : Prop :=
  let m := n-s.k
  2 ≤ s.k ∧ s.k+5 ≤ n ∧ 0 < s.radius ∧ 0 ≤ s.sample ∧
  0 < samplingSinLower s.k ∧ 0 ≤ samplingCosLower s.k ∧ samplingUpper n s.k ≤ s.sample ∧
  ((1 ≤ s.unit 0 ∧ (∀ i : Fin (m-1), let j := (i:ℕ)+2
    min ((Nat.fast_choose m j:ℚ)*((1000/433)/(m:ℚ))^j)
      ((∑ l∈range j, s.unit l*descentPowerBound m (j-l))/(j:ℚ)) ≤ s.unit j)) ∨
    (2 ≤ m ∧ m ≤ 17 ∧ s.unitCoefficients=PeeledRoots.peeledRow m)) ∧
  (line+s.sample*s.radius ≤ (913/500:ℚ)*s.radius ∨
    (∑ i∈range m, s.rootTerm n old (m-i) line) < 1) ∧
  (line+s.sample*s.radius)/(913/500) ≤ s.energyScale ∧
  s.after.size=m+1 ∧ (∀ i : Fin (m-1), let j := (i:ℕ)+2
    s.nextCap n old j ≤ descentEntry s.after j)
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
instance (s : DerivativeDescentStep) (n : ℕ) (old : Array ℕ) (line : ℚ) :
    Decidable (s.valid n old line) := by
  unfold valid
  infer_instance
end DerivativeDescentStep
end EHP.Certificates
end
section
namespace EHP.Certificates
structure SamplingTrigBounds where
  sinLow : ℚ
  sinHigh : ℚ
  cosLow : ℚ
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def samplingTrigBounds : ℕ → SamplingTrigBounds
  | 2 => ⟨7071066/10000000, 7071069/10000000, 7071066/10000000⟩
  | 3 => ⟨4999998/10000000, 5000001/10000000, 8660253/10000000⟩
  | 4 => ⟨3826833/10000000, 3826836/10000000, 9238794/10000000⟩
  | 5 => ⟨3090168/10000000, 3090171/10000000, 9510564/10000000⟩
  | 6 => ⟨2588189/10000000, 2588191/10000000, 9659257/10000000⟩
  | 7 => ⟨278151/1250000, 222521/1000000, 4874639/5000000⟩
  | 8 => ⟨975451/5000000, 243863/1250000, 2451963/2500000⟩
  | 9 => ⟨1736481/10000000, 1736483/10000000, 9848077/10000000⟩
  | _ => ⟨0,0,0⟩
structure RadialSamplingRow where
  cutoff : ℚ
  radius : ℚ
  resolvent : ℚ
  rate : ℚ
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def descentRadialRow : ℕ → RadialSamplingRow
  | 2 => ⟨133/100, 2827/5000, 147/100, 463/1000⟩
  | 3 => ⟨138/100, 1313/2500, 1381/1000, 381/1000⟩
  | 4 => ⟨142/100, 62/125, 1327/1000, 359/1000⟩
  | 5 => ⟨145/100, 4757/10000, 1293/1000, 389/1000⟩
  | _ => ⟨0,0,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def descentRadialRowAt (n k : ℕ) : RadialSamplingRow :=
  if n=14 then match k with
    | 2 => ⟨13/10,29589/50000,30779/20000,2453/6250⟩
    | 3 => ⟨133/100,28269/50000,29397/20000,19643/50000⟩
    | 4 => ⟨34/25,6759/12500,141319/100000,7473/20000⟩
    | 5 => ⟨69/50,13129/25000,138083/100000,44191/100000⟩
    | 6 => ⟨141/100,10061/20000,3347/2500,7851/20000⟩
    | 7 => ⟨36/25,48231/100000,26063/20000,17061/50000⟩
    | 8 => ⟨73/50,23459/50000,128227/100000,7511/20000⟩
    | 9 => ⟨37/25,45659/100000,126339/100000,40711/100000⟩
    | _ => ⟨0,0,0,0⟩
  else if n=13 then match k with
    | 2 => ⟨13/10,29589/50000,30779/20000,46889/100000⟩
    | 3 => ⟨67/50,27849/50000,9061/6250,19399/50000⟩
    | 4 => ⟨137/100,10657/20000,139651/100000,3851/10000⟩
    | 5 => ⟨7/5,25513/50000,67601/50000,3683/10000⟩
    | 6 => ⟨143/100,12227/25000,131441/100000,34257/100000⟩
    | 7 => ⟨29/20,2973/6250,25849/20000,39439/100000⟩
    | 8 => ⟨37/25,45659/100000,126339/100000,8821/25000⟩
    | _ => ⟨0,0,0,0⟩
  else if n=9 then match k with
    | 2 => ⟨27/20,13719/25000,14309/10000,8373/20000⟩
    | 3 => ⟨139/100,51763/100000,136601/100000,43573/100000⟩
    | 4 => ⟨36/25,48231/100000,26063/20000,4613/12500⟩
    | _ => ⟨0,0,0,0⟩
  else if n=8 then match k with
    | 2 => ⟨137/100,10657/20000,139651/100000,10151/25000⟩
    | 3 => ⟨71/50,49599/100000,33157/25000,38707/100000⟩
    | _ => ⟨0,0,0,0⟩
  else descentRadialRow k
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def radialContourFraction : ℚ := 9999/10000
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def radialProductFactor : ℚ := 14143/10000
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def RadialSamplingRow.errorUpper (r : RadialSamplingRow) (n k : ℕ) : ℚ :=
  let t := samplingTrigBounds k
  samplingPiUpper*((n-k:ℕ):ℚ)*r.cutoff*
    (1/((k:ℚ)*t.sinLow)-2/samplingPiUpper+
      (2/samplingPiLower-t.cosLow/((k:ℚ)*t.sinHigh))*r.rate/(2*(n:ℚ)-1))
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def RadialSamplingRow.valid (r : RadialSamplingRow) (n k : ℕ) (sample : ℚ) : Prop :=
  2 ≤ k ∧ k ≤ 9 ∧ 1 < r.cutoff ∧ r.cutoff ≤ 2 ∧ 1 < radialContourFraction*r.cutoff ∧
  0 ≤ r.radius ∧ r.radius < 1 ∧ 1/(radialContourFraction*r.cutoff^2) ≤ r.radius ∧
  1/(1-r.radius^2) ≤ r.resolvent ∧ r.resolvent ≤ 2 ∧ 0 ≤ r.rate ∧ r.rate ≤ 1 ∧
  (2*r.resolvent)^k*radialProductFactor^(n-k)/(radialContourFraction*r.cutoff)^(2*n) ≤ r.rate ∧
  r.errorUpper n k ≤ sample
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
instance instDecidableRadialSamplingRow (r : RadialSamplingRow) (n k : ℕ) (sample : ℚ) :
    Decidable (r.valid n k sample) := by
  unfold RadialSamplingRow.valid
  infer_instance
end EHP.Certificates
end
section
open Finset
namespace EHP.Certificates
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def samplingFactorLower (k : ℕ) : ℚ :=
  1/(1-(samplingPiLower/(2*(k:ℚ)))^2/6+(samplingAngleUpper k)^4/120)
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def descentContourRate (n k : ℕ) : ℚ :=
  (2:ℚ)^k*(17/12:ℚ)^(n-k)/((999/1000:ℚ)^2*(42/25:ℚ)^2-999/1000)^n
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def rationalContourSamplingUpper (n k : ℕ) (T ρ : ℚ) : ℚ :=
  samplingPiUpper*((n-k:ℕ):ℚ)*T*
    (1/((k:ℚ)*samplingSinLower k)-2/samplingPiUpper+
      (2/samplingPiLower-samplingCosLower k/((k:ℚ)*samplingAngleUpper k))*
        ρ/(2*(n:ℚ)-1))
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def contourSamplingUpper (n k : ℕ) : ℚ :=
  rationalContourSamplingUpper n k (42/25) (descentContourRate n k)
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def descentDiskRate (n k : ℕ) : ℚ :=
  (2*(5/4:ℚ))^k*(17/12:ℚ)^(n-k)/
    (((999/1000:ℚ)*(3/2))^(2*n)*(179/200:ℚ)^(n-k))
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def diskSamplingUpper (n k : ℕ) : ℚ :=
  rationalContourSamplingUpper n k (3/2) (descentDiskRate n k)
structure DescentRadiusBand where
  upper : ℚ
  share : ℚ
  remaining : ℚ
  scale : ℚ
namespace DescentRadiusBand
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def coefficient (b : DescentRadiusBand) (m j : ℕ) (lo : ℚ) : ℚ :=
  min (min (peelCap (PeeledRoots.peeledRow m) j)
    (peelTranslated (m-1) j (PeeledRoots.peeledRow (m-1)) b.upper b.remaining)
    ) (markedMeanCap (m-1) lo b.upper j)
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def rootTerm (b : DescentRadiusBand) (n m : ℕ) (old : Array ℕ) (lo : ℚ) (j : ℕ) : ℚ :=
  let fresh := b.coefficient m j lo/lo^j
  if j < old.size then min fresh
    ((descentEntry old j/descentChooseRatio n m j)/(lo*b.scale)^j) else fresh
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def nextCap (b : DescentRadiusBand) (n m : ℕ) (old : Array ℕ) (j : ℕ) (lo : ℚ) : ℚ :=
  let fresh := descentChooseRatio n m j*b.coefficient m j lo*b.scale^j
  if j < old.size then min (descentEntry old j) fresh else fresh
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def valid (b : DescentRadiusBand) (n m : ℕ) (old after : Array ℕ)
    (line sample gain lo : ℚ) : Prop :=
  0 ≤ lo ∧ lo ≤ b.upper ∧ b.upper ≤ 1 ∧
  0 ≤ b.share ∧ b.share < 1 ∧ 0 < b.remaining ∧ 0 < b.scale ∧
  1 ≤ (m:ℚ)*(b.share/(1+((m-1:ℕ):ℚ)*b.share))*lo+(1-b.share)*b.remaining ∧
  (line + sample*b.upper*b.scale ≤ (913/500:ℚ)*gain*b.scale ∨
    (0 < lo ∧ (∑ i ∈ range m, b.rootTerm n m old lo (m-i)) < 1)) ∧
  (∀ i : Fin (m-1), let j := (i:ℕ)+2; b.nextCap n m old j lo ≤ descentEntry after j)
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
instance instDecidableRadiusBand (b : DescentRadiusBand) (n m : ℕ) (old after : Array ℕ) (line sample gain lo : ℚ) :
    Decidable (b.valid n m old after line sample gain lo) := by
  unfold valid
  infer_instance
end DescentRadiusBand
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def descentRadiusCover (n m : ℕ) (old after : Array ℕ) (line sample gain : ℚ) :
    ℚ → List DescentRadiusBand → Bool
  | lo, [] => decide (1 ≤ lo)
  | lo, b::bs => decide (b.valid n m old after line sample gain lo) &&
    descentRadiusCover n m old after line sample gain b.upper bs
structure ConditionalDescentStep where
  k : ℕ
  sample : ℚ
  gain : ℚ
  after : Array ℕ
  bands : List DescentRadiusBand
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def ConditionalDescentStep.valid (s : ConditionalDescentStep) (n : ℕ) (old : Array ℕ)
    (line : ℚ) : Prop :=
  let m := n-s.k
  2 ≤ s.k ∧ s.k+5 ≤ n ∧ m ≤ 17 ∧ 0 ≤ s.sample ∧ 0 < s.gain ∧
  0 < samplingSinLower s.k ∧ 0 ≤ samplingCosLower s.k ∧
  ((samplingUpper n s.k ≤ s.sample ∨ (descentContourRate n s.k ≤ 1 ∧ contourSamplingUpper n s.k ≤ s.sample) ∨
    (descentDiskRate n s.k ≤ 1 ∧ diskSamplingUpper n s.k ≤ s.sample)) ∨
    (descentRadialRowAt n s.k).valid n s.k s.sample) ∧
  s.gain ≤ samplingFactorLower s.k ∧ s.after.size=m+1 ∧
  descentRadiusCover n m old s.after line s.sample s.gain 0 s.bands=true
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
instance instDecidableConditionalDescentStep (s : ConditionalDescentStep) (n : ℕ) (old : Array ℕ) (line : ℚ) :
    Decidable (s.valid n old line) := by unfold ConditionalDescentStep.valid; infer_instance
end EHP.Certificates
end
section
open Finset
namespace EHP.Certificates
structure CollinearMomentRow where
  threshold : ℚ
  scale : ℚ
  radius : ℚ
  energy : ℚ
  denominator : ℕ
  coefficients : Array ℕ
  dilatedCoefficients : Array ℕ
  smallMoments : Array ℕ
  largeMoments : Array ℕ
namespace CollinearMomentRow
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def entry (w : CollinearMomentRow) (a : Array ℕ) (j : ℕ) : ℚ :=
  (a[j]?.getD 0 : ℚ) / (w.denominator : ℚ)
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def cap (w : CollinearMomentRow) (n : ℕ) (large : Bool) (j : ℕ) : ℚ :=
  if j=1 then (if large then (n:ℚ) else w.threshold)
  else w.entry (if large then w.dilatedCoefficients else w.coefficients) j
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def moment (w : CollinearMomentRow) (large : Bool) (j : ℕ) : ℚ :=
  w.entry (if large then w.largeMoments else w.smallMoments) j
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def derivativeCap (w : CollinearMomentRow) (n : ℕ) (large : Bool) (j : ℕ) : ℚ :=
  ((n-j:ℕ):ℚ) / (n:ℚ) * w.cap n large (n-j)
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def amplitude (w : CollinearMomentRow) (n : ℕ) (large : Bool) (j : ℕ) : ℚ :=
  (1-(j:ℚ)/(n:ℚ)) * w.cap n large j
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def newtonMajorizes (w : CollinearMomentRow) (n : ℕ) (large : Bool) (N : ℕ) : Prop :=
  ∀ t : Fin N, let k := (t:ℕ)+1
    let D := w.derivativeCap n large
    let M := w.moment large
    (k:ℚ)*D k + (∑ j∈range (k-1), D (j+1)*M (k-(j+1))) ≤ M k
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def valid (w : CollinearMomentRow) (n : ℕ) : Prop :=
  3 ≤ n ∧ 0 < w.denominator ∧ 0 < w.threshold ∧ 0 < w.scale ∧
  (n:ℚ)*w.scale^(n-1) ≤ w.threshold ∧ 0 < w.radius ∧ 0 ≤ w.energy ∧
  (∀ i : Fin (n-2), let j := (i:ℕ)+2
    w.cap n false j / w.scale^(n-j) ≤ w.cap n true j) ∧
  w.newtonMajorizes n false (2*n) ∧ w.newtonMajorizes n true n ∧
  (∑ i∈range (n-1), w.derivativeCap n true (n-1-i)*w.radius^i)  <  w.radius^(n-1) ∧
  (∑ j∈range (n-1-1), w.derivativeCap n true (n-1-(j+1))^2) ≤ w.energy^2 ∧
  ((∑ j∈Ico 1 n, ∑ k∈Ico 1 n,
    w.amplitude n false j * w.amplitude n false k * w.moment false (j+k)) +
    (∑ j∈Ico 1 n, w.amplitude n false j*w.moment false j)^2 / ((n:ℚ)-1)  <  2) ∧
  (∑ j∈Ico 2 n, w.amplitude n true j *
    (w.moment true (j-1)+w.moment true (j+1)+
     w.energy*(1+(w.radius+1)^2*w.radius^(j-1)/4)))  <
    ((n:ℚ)-1)*(((n:ℚ)-1)-w.moment true 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
instance (w : CollinearMomentRow) (n : ℕ) (large : Bool) (N : ℕ) :
    Decidable (w.newtonMajorizes n large N) := by unfold newtonMajorizes; infer_instance
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
instance (w : CollinearMomentRow) (n : ℕ) : Decidable (w.valid n) := by
  unfold valid
  infer_instance
end CollinearMomentRow
end EHP.Certificates
end
section
namespace EHP.Certificates
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def conditionalDescentCovers (line : ℚ) (w : CollinearMomentRow) (n : ℕ) (old : Array ℕ) :
    List ConditionalDescentStep → Bool
  | [] => decide (∀ i : Fin (n-2), let j := (i:ℕ)+2
      n-j < old.size ∧ descentEntry old (n-j) ≤ w.entry w.coefficients j)
  | s::steps => decide (s.valid n old line) && conditionalDescentCovers line w n s.after steps
end EHP.Certificates
end
section
namespace EHP.Certificates
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def descentCoversAt (line : ℚ) (w : CollinearMomentRow) (n : ℕ) (old : Array ℕ) :
    List DerivativeDescentStep → Bool
  | [] => decide (∀ i : Fin (n-2), let j := (i:ℕ)+2
      n-j < old.size ∧ descentEntry old (n-j) ≤ w.entry w.coefficients j)
  | s::steps => decide (s.valid n old line) && descentCoversAt line w n s.after steps
abbrev descentCovers := descentCoversAt (49/60)
end EHP.Certificates
end
section
namespace EHP.Certificates.PeeledRoots
variable (E : (m : ℕ) → (Fin m → ℂ) → ℝ → Prop)
variable (hRad : ∀ (m : ℕ) (ξ : Fin m → ℂ) (A : ℝ), 0  <  A → (∑ j, ξ j)=0 →
      E m ξ A → (∀ i, ‖ξ i‖ ≤ A) ∧ (∑ i, ‖ξ i‖) ≤ (1000/433)*A)
variable (hPeel : ∀ (m : ℕ), (0  <  m) → ∀ (ξ : Fin (m+1) → ℂ), (∑ j, ξ j)=0 →
      ∀ (i : Fin (m+1)) (A l b s : ℝ), 0  <  A → l*A ≤ ‖ξ i‖ →
      0 ≤ b → b  <  1 → 0 ≤ s → 1 ≤ ((m:ℝ)+1)*(b/(1+(m:ℝ)*b))*l+(1-b)*s →
      E (m+1) ξ A → E m (fun j => ξ (i.succAbove j)+ξ i/(m:ℂ)) (s*A))
include hRad in
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem bounds2 : PeeledCoefficientBounds E 2 caps2 :=
  certify_peeled_quadratic E hRad caps2 (by decide +kernel) (by decide +kernel)
include hRad hPeel in
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem bounds3 : PeeledCoefficientBounds E 3 caps3 :=
  certify_peeled_row E hRad hPeel 2 (by decide) caps2 caps3 (bounds2 E hRad)
    (by decide +kernel) cover3 checked3
include hRad hPeel in
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem bounds4 : PeeledCoefficientBounds E 4 caps4 :=
  certify_peeled_row E hRad hPeel 3 (by decide) caps3 caps4 (bounds3 E hRad hPeel)
    (by decide +kernel) cover4 checked4
include hRad hPeel in
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem bounds5 : PeeledCoefficientBounds E 5 caps5 :=
  certify_peeled_row E hRad hPeel 4 (by decide) caps4 caps5 (bounds4 E hRad hPeel)
    (by decide +kernel) cover5 checked5
include hRad hPeel in
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem bounds6 : PeeledCoefficientBounds E 6 caps6 :=
  certify_peeled_row E hRad hPeel 5 (by decide) caps5 caps6 (bounds5 E hRad hPeel)
    (by decide +kernel) cover6 checked6
include hRad hPeel in
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem bounds7 : PeeledCoefficientBounds E 7 caps7 :=
  certify_peeled_row E hRad hPeel 6 (by decide) caps6 caps7 (bounds6 E hRad hPeel)
    (by decide +kernel) cover7 checked7
include hRad hPeel in
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem bounds8 : PeeledCoefficientBounds E 8 caps8 :=
  certify_peeled_row E hRad hPeel 7 (by decide) caps7 caps8 (bounds7 E hRad hPeel)
    (by decide +kernel) cover8 checked8
include hRad hPeel in
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem bounds9 : PeeledCoefficientBounds E 9 caps9 :=
  certify_peeled_row E hRad hPeel 8 (by decide) caps8 caps9 (bounds8 E hRad hPeel)
    (by decide +kernel) cover9 checked9
include hRad hPeel in
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem bounds10 : PeeledCoefficientBounds E 10 caps10 :=
  certify_peeled_row E hRad hPeel 9 (by decide) caps9 caps10 (bounds9 E hRad hPeel)
    (by decide +kernel) cover10 checked10
include hRad hPeel in
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem bounds11 : PeeledCoefficientBounds E 11 caps11 :=
  certify_peeled_row E hRad hPeel 10 (by decide) caps10 caps11 (bounds10 E hRad hPeel)
    (by decide +kernel) cover11 checked11
include hRad hPeel in
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem bounds12 : PeeledCoefficientBounds E 12 caps12 :=
  certify_peeled_row E hRad hPeel 11 (by decide) caps11 caps12 (bounds11 E hRad hPeel)
    (by decide +kernel) cover12 checked12
include hRad hPeel in
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem bounds_for_degree (m : ℕ) (hm : 2 ≤ m) (hm' : m ≤ 12) :
    PeeledCoefficientBounds E m (peeledRow m) := by
  interval_cases m
  · exact bounds2 E hRad
  · exact bounds3 E hRad hPeel
  · exact bounds4 E hRad hPeel
  · exact bounds5 E hRad hPeel
  · exact bounds6 E hRad hPeel
  · exact bounds7 E hRad hPeel
  · exact bounds8 E hRad hPeel
  · exact bounds9 E hRad hPeel
  · exact bounds10 E hRad hPeel
  · exact bounds11 E hRad hPeel
  · exact bounds12 E hRad hPeel
end EHP.Certificates.PeeledRoots
end
section
noncomputable section
open Polynomial Finset
open scoped ENNReal
namespace EHP
open Certificates
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem root_normalized_coefficient_sum (G : ℂ[X]) (hG : G.Monic) (m : ℕ)
    (hd : G.natDegree=m) (z : ℂ) (hz : z ≠ 0) (hr : G.eval z=0) :
    1 ≤ ∑ i∈range m, ‖G.coeff i‖/‖z‖^(m-i) := by
  by_contra! h
  have hz' := norm_pos_iff.mpr hz
  have hsum : (∑ i∈range m, ‖G.coeff i‖/‖z‖^(m-i))*‖z‖^m =
      ∑ i∈range m, ‖G.coeff i‖*‖z‖^i := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    have he : ‖z‖^m=‖z‖^(m-i)*‖z‖^i := by rw [←pow_add,Nat.sub_add_cancel (mem_range.mp hi).le]
    rw [he]
    field_simp
  have hh := mul_lt_mul_of_pos_right h (pow_pos hz' m)
  rw [hsum,one_mul] at hh
  have hg : ‖G.coeff m‖=1 := by rw [←hd,coeff_natDegree,hG.leadingCoeff,norm_one]
  have hlt := root_radius_of_coefficient_sum G m hd.le (fun i => ‖G.coeff i‖)
    (fun _ _ => le_rfl) ‖z‖ hz' (by simpa only [hg,one_mul] using hh) z hr
  exact (lt_irrefl _) hlt
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem descent_choose_ratio_pos (n m j : ℕ) (hm : m ≤ n) (hj : j ≤ m) :
    0 < (descentChooseRatio n m j:ℝ) := by
  simp only [descentChooseRatio,←Nat.choose_eq_fast_choose,Rat.cast_div,Rat.cast_natCast]
  exact div_pos (by exact_mod_cast Nat.choose_pos (hj.trans hm)) (by exact_mod_cast Nat.choose_pos hj)
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem descent_derivative_ratio (F : ℂ[X]) (n k j : ℕ) (hd : F.natDegree=n)
    (hk : k ≤ n) (hj : j ≤ n-k) :
    ‖F.coeff (n-j)‖=(descentChooseRatio n (n-k) j:ℝ)*
      ‖(monicIteratedDerivative F k).coeff (n-k-j)‖ := by
  have h := congrArg norm (monicIteratedDerivative_coefficient_ratio F k j (by omega) (by omega))
  simp only [hd,norm_mul,norm_div,Complex.norm_natCast] at h
  simpa only [descentChooseRatio,←Nat.choose_eq_fast_choose,Rat.cast_div,Rat.cast_natCast] using h.symm
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem descent_root_fraction (L e R r g t : ℝ) (j : ℕ) (hL : 0 < L) (he : 0 ≤ e)
    (hr : 0 < r) (hR : r ≤ R) (hg : 0 ≤ g)
    (ht : t ≤ g*((L+e*R)/(913/500))^j) :
    t/R^j ≤ g*((L/r+e)/(913/500))^j := by
  have hR₀ := hr.trans_le hR
  have hid : ((L+e*R)/(913/500))/R=(L/R+e)/(913/500) := by field_simp
  have hcmp := div_le_div_of_nonneg_left hL.le hr hR
  have hdiv : (L/R+e)/(913/500) ≤ (L/r+e)/(913/500) :=
    div_le_div_of_nonneg_right (add_le_add hcmp (le_refl e)) (by norm_num : (0:ℝ) ≤ 913/500)
  calc
    _ ≤ (g*((L+e*R)/(913/500))^j)/R^j := div_le_div_of_nonneg_right ht (pow_pos hR₀ _).le
    _ = g*(((L+e*R)/(913/500))/R)^j := by
      rw [div_pow ((L+e*R)/(913/500)) R j,mul_div_assoc]
    _ = g*((L/R+e)/(913/500))^j := by rw [hid]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (div_nonneg (add_nonneg (div_nonneg hL.le hR₀.le) he) (by norm_num)) hdiv j) hg
end EHP
end
namespace EHP
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
namespace Certificates
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def CoefficientsWithin (F : ℂ[X]) (n : ℕ) (bounds : Array ℕ) : Prop :=
  ∀ j, 1 ≤ j → j < bounds.size → ‖F.coeff (n-j)‖ ≤ (descentEntry bounds j:ℝ)
end Certificates
end
end EHP
section
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
namespace EHP.Certificates.DescentRadiusBand
variable (E : (m : ℕ) → (Fin m → ℂ) → ℝ → Prop)
variable (hRad : ∀ (m : ℕ) (ξ : Fin m → ℂ) (A : ℝ), 0  <  A → (∑ j, ξ j)=0 →
      E m ξ A → (∀ i, ‖ξ i‖ ≤ A) ∧ (∑ i, ‖ξ i‖) ≤ (1000/433)*A)
variable (hPeel : ∀ (m : ℕ), (0  <  m) → ∀ (ξ : Fin (m+1) → ℂ), (∑ j, ξ j)=0 →
      ∀ (i : Fin (m+1)) (A l b s : ℝ), 0  <  A → l*A ≤ ‖ξ i‖ →
      0 ≤ b → b  <  1 → 0 ≤ s → 1 ≤ ((m:ℝ)+1)*(b/(1+(m:ℝ)*b))*l+(1-b)*s →
      E (m+1) ξ A → E m (fun j => ξ (i.succAbove j)+ξ i/(m:ℂ)) (s*A))
include hRad hPeel in
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem bound_labeled (b : DescentRadiusBand) {m : ℕ} (hm : 3 ≤ m) (hm' : m ≤ 12)
    (ξ : Fin m → ℂ) (hc : ∑ j, ξ j=0) (i : Fin m) (A : ℝ) (hA : 0 < A)
    (hU : E _ ξ A)
    (lo : ℚ) (hlo : (lo:ℝ)*A ≤ ‖ξ i‖) (hhi : ‖ξ i‖ ≤ (b.upper:ℝ)*A)
    (hup : 0 ≤ b.upper) (hb : 0 ≤ b.share) (hb' : b.share < 1) (hs : 0 < b.remaining)
    (hnum : 1 ≤ (m:ℚ)*(b.share/(1+((m-1:ℕ):ℚ)*b.share))*lo+(1-b.share)*b.remaining)
    (j : ℕ) (hj : j ≤ m) :
    ‖(labeledPolynomial ξ).coeff (m-j)‖ ≤ (b.coefficient m j lo:ℝ)*A^j := by
  cases m with
  | zero => omega
  | succ t =>
    have hu := PeeledRoots.bounds_for_degree E hRad hPeel (t+1) (by omega) hm' ξ A hA hc hU j hj
    have halloc : 1 ≤ ((t:ℚ)+1)*(b.share/(1+(t:ℚ)*b.share))*lo+(1-b.share)*b.remaining := by
      simpa only [Nat.cast_succ,Nat.add_sub_cancel] using hnum
    have ht := peeled_translation_bound E hPeel (by omega : 0 < t) ξ hc i A hA hU
      (PeeledRoots.peeledRow t) (PeeledRoots.bounds_for_degree E hRad hPeel t (by omega) (by omega))
      lo b.upper b.share b.remaining hlo hhi hup hb hb' hs halloc j hj
    have hmarked := marked_root_coefficient_mean (by omega : 0 < t) ξ i A hA
      (peeled_total_radius E hRad ξ A hA hc hU) lo b.upper hlo hhi j hj
    simp only [coefficient,Nat.add_sub_cancel,Rat.cast_min,min_mul_of_nonneg _ _ (pow_pos hA j).le]
    exact le_min (le_min hu ht) hmarked
end EHP.Certificates.DescentRadiusBand
end
section
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
namespace EHP.Certificates.DescentRadiusBand
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem root_fraction (b : DescentRadiusBand) (n m : ℕ) (old : Array ℕ)
    (lo : ℚ) (j : ℕ) (R A c : ℝ) (hlo : 0 < (lo:ℝ)) (hs : 0 < (b.scale:ℝ))
    (hA : (b.scale:ℝ) ≤ A) (hR : (lo:ℝ)*A ≤ R) (hc : 0 ≤ c)
    (hnew : c ≤ (b.coefficient m j lo:ℝ)*A^j)
    (hprevious : j < old.size → c ≤ (descentEntry old j:ℝ)/(descentChooseRatio n m j:ℝ))
    :
    c/R^j ≤ (b.rootTerm n m old lo j:ℝ) := by
  have ha := hs.trans_le hA
  have hr := (mul_pos hlo ha).trans_le hR
  have hc' : 0 ≤ (b.coefficient m j lo:ℝ) := by
    by_contra! h
    exact (not_lt_of_ge (hc.trans hnew)) (mul_neg_of_neg_of_pos h (pow_pos ha j))
  have hfresh : c/R^j ≤ (b.coefficient m j lo:ℝ)/(lo:ℝ)^j := by
    calc
      _ ≤ ((b.coefficient m j lo:ℝ)*A^j)/R^j :=
        div_le_div_of_nonneg_right hnew (pow_pos hr j).le
      _ ≤ ((b.coefficient m j lo:ℝ)*A^j)/((lo:ℝ)*A)^j :=
        div_le_div_of_nonneg_left (mul_nonneg hc' (pow_pos ha _).le)
          (pow_pos (mul_pos hlo ha) j) (pow_le_pow_left₀ (mul_pos hlo ha).le hR j)
      _ = _ := by rw [mul_pow]; field_simp
  unfold rootTerm
  split_ifs with hjold
  · rw [Rat.cast_min]
    refine le_min (by push_cast; exact hfresh) ?_
    have hp := hprevious hjold
    have hd : (lo:ℝ)*(b.scale:ℝ) ≤ R :=
      (mul_le_mul_of_nonneg_left hA hlo.le).trans hR
    push_cast
    exact (div_le_div_of_nonneg_right hp (pow_pos hr j).le).trans
      (div_le_div_of_nonneg_left (hc.trans hp) (pow_pos (mul_pos hlo hs) j)
        (pow_le_pow_left₀ (mul_pos hlo hs).le hd j))
  · push_cast
    exact hfresh
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem bound_scale (b : DescentRadiusBand) (n m : ℕ) (old : Array ℕ)
    (lo line sample gain : ℚ) (hl : 0 < (line:ℝ)) (he : 0 ≤ (sample:ℝ))
    (hs : 0 < (b.scale:ℝ)) (G : ℂ[X]) (hG : G.Monic)
    (hd : G.natDegree=m) (z : ℂ) (hz : G.eval z=0) (A : ℝ) (ha : 0 < A)
    (hlo : (lo:ℝ)*A ≤ ‖z‖) (hhi : ‖z‖ ≤ (b.upper:ℝ)*A)
    (hbudget : (913/500:ℝ)*(gain:ℝ)*A ≤ (line:ℝ)+(sample:ℝ)*‖z‖)
    (hnew : ∀ j, 0 < j → j ≤ m → ‖G.coeff (m-j)‖ ≤ (b.coefficient m j lo:ℝ)*A^j)
    (hprev : ∀ j, 0 < j → j ≤ m → j < old.size →
      ‖G.coeff (m-j)‖ ≤ (descentEntry old j:ℝ)/(descentChooseRatio n m j:ℝ))
    (hchoice : line+sample*b.upper*b.scale ≤ (913/500:ℚ)*gain*b.scale ∨
      (0 < lo ∧ (∑ i ∈ range m, b.rootTerm n m old lo (m-i)) < 1)) :
    A ≤ (b.scale:ℝ) := by
  by_contra! hlarge
  rcases hchoice with hb | ⟨hpos,hr⟩
  · have h := (Rat.cast_le (K:=ℝ)).mpr hb
    push_cast at h
    have hdiff : 0 < (913/500:ℝ)*(gain:ℝ)-(sample:ℝ)*(b.upper:ℝ) := by
      by_contra! hno
      linarith only [h,hl,mul_nonpos_of_nonpos_of_nonneg hno hs.le]
    have hup := mul_le_mul_of_nonneg_left hhi he
    linarith only [h,hbudget,hup,mul_pos (sub_pos.mpr hlarge) hdiff]
  · have hpos' := (Rat.cast_pos (K:=ℝ)).mpr hpos
    have hR := (mul_pos hpos' ha).trans_le hlo
    have hlower := root_normalized_coefficient_sum G hG m hd z (norm_pos_iff.mp hR) hz
    have hupper := Finset.sum_le_sum (s:=range m) (fun i hmem =>
      root_fraction b n m old lo (m-i) ‖z‖ A ‖G.coeff i‖ hpos' hs hlarge.le hlo
        (norm_nonneg _) (by
          have hi := mem_range.mp hmem
          simpa only [Nat.sub_sub_self hi.le] using hnew (m-i) (by omega) (by omega))
        (by
          intro hk
          have hi := mem_range.mp hmem
          simpa only [Nat.sub_sub_self hi.le] using hprev (m-i) (by omega) (by omega) hk))
    have hstrict := (Rat.cast_lt (K:=ℝ)).mpr hr
    push_cast at hstrict
    exact (not_lt_of_ge (hlower.trans hupper)) hstrict
end EHP.Certificates.DescentRadiusBand
end
namespace EHP.Certificates
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
variable (E : (m : ℕ) → (Fin m → ℂ) → ℝ → Prop)
variable (hRad : ∀ (m : ℕ) (ξ : Fin m → ℂ) (A : ℝ), 0  <  A → (∑ j, ξ j)=0 →
      E m ξ A → (∀ i, ‖ξ i‖ ≤ A) ∧ (∑ i, ‖ξ i‖) ≤ (1000/433)*A)
variable (hPeel : ∀ (m : ℕ), (0  <  m) → ∀ (ξ : Fin (m+1) → ℂ), (∑ j, ξ j)=0 →
      ∀ (i : Fin (m+1)) (A l b s : ℝ), 0  <  A → l*A ≤ ‖ξ i‖ →
      0 ≤ b → b  <  1 → 0 ≤ s → 1 ≤ ((m:ℝ)+1)*(b/(1+(m:ℝ)*b))*l+(1-b)*s →
      E (m+1) ξ A → E m (fun j => ξ (i.succAbove j)+ξ i/(m:ℂ)) (s*A))
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem radius_band_exists (n m : ℕ) (old after : Array ℕ)
    (line sample gain : ℚ) (bands : List DescentRadiusBand) (lo : ℚ) (x : ℝ)
    (hstart : lo < 1) (hlo : (lo:ℝ) ≤ x) (hend : x ≤ 1)
    (hcover : descentRadiusCover n m old after line sample gain lo bands=true) :
    ∃ (b : DescentRadiusBand) (lower : ℚ), b.valid n m old after line sample gain lower ∧
      (lower:ℝ) ≤ x ∧ x ≤ (b.upper:ℝ) := by
  induction bands generalizing lo with
  | nil =>
    simp only [descentRadiusCover,decide_eq_true_eq] at hcover
    exact ((not_le_of_gt hstart) hcover).elim
  | cons b bs ih =>
    simp only [descentRadiusCover,Bool.and_eq_true,decide_eq_true_eq] at hcover
    by_cases hx : x ≤ (b.upper:ℝ)
    · exact ⟨b,lo,hcover.1,hlo,hx⟩
    · have h := (lt_of_not_ge hx).trans_le hend
      exact ih b.upper (by exact_mod_cast h) (le_of_lt (lt_of_not_ge hx)) hcover.2
include hRad hPeel in
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem propagate_of_witness (s : ConditionalDescentStep) (n : ℕ) (old : Array ℕ)
    (line : ℚ) (hlinepos : 0 < line) (hk : 2 ≤ s.k) (hkn : s.k+3 ≤ n) (hmax : n-s.k ≤ 12)
    (he : 0 ≤ s.sample) (hg : 0 < s.gain) (hgain : s.gain ≤ samplingFactorLower s.k)
    (hsize : s.after.size=n-s.k+1)
    (hcover : descentRadiusCover n (n-s.k) old s.after line s.sample s.gain 0 s.bands=true)
    (F : ℂ[X]) (hF : F.Monic) (hd : F.natDegree=n) (hc : IsCentered F)
    (energy : ∃ ξ : Fin (monicIteratedDerivative F s.k).natDegree → ℂ,
      (List.ofFn ξ : Multiset ℂ) = (monicIteratedDerivative F s.k).roots ∧
      ∃ (i : Fin (monicIteratedDerivative F s.k).natDegree) (A : ℝ),
      0  <  A ∧ ‖ξ i‖ ≤ A ∧ (∀ j, ‖ξ j‖ ≤ ‖ξ i‖) ∧ E _ ξ A ∧
      (913/500:ℝ)*(s.gain:ℝ)*A ≤ (line:ℝ)+(s.sample:ℝ)*‖ξ i‖)
    (hold : CoefficientsWithin F n old) : CoefficientsWithin F n s.after := by
  let m := n-s.k
  let G := monicIteratedDerivative F s.k
  have hm : 3 ≤ m := by dsimp [m]; omega
  have hG := monicIteratedDerivative_monic F hF s.k (by omega)
  have hGc := monicIteratedDerivative_centered F hF hc s.k (by omega)
  have hdeg : G.natDegree=m := (monicIteratedDerivative_natDegree F hF s.k (by omega)).trans (by rw [hd])
  obtain ⟨ξ,hξ,i,A,hA,hrA,hM,hU,hid⟩ := energy
  let R := ‖ξ i‖
  have hR₀ : 0 ≤ R := norm_nonneg _
  have hl := (Rat.cast_pos (K:=ℝ)).mpr hlinepos
  have he' := (Rat.cast_nonneg (K:=ℝ)).mpr he
  obtain ⟨b,lo,hb,hstart,hend⟩ := radius_band_exists n m old s.after line s.sample s.gain
    s.bands 0 (R/A) (by decide) (by simpa only [Rat.cast_zero] using div_nonneg hR₀ hA.le)
    ((div_le_one hA).mpr hrA) hcover
  obtain ⟨hlo,horder,_,hshare,hshare',hrem,hsc,halloc,hchoice,hafter⟩ := hb
  have hstart' := (le_div_iff₀ hA).mp hstart
  have hend' := (div_le_iff₀ hA).mp hend
  have hcenter : ∑ j, ξ j=0 := by
    have h := (isCentered_iff_sum_roots G hG (by omega)).mp hGc
    rw [←hξ] at h
    simpa only [Multiset.sum_coe,List.sum_ofFn] using h
  have hnew (j : ℕ) (hj : j ≤ m) : ‖G.coeff (m-j)‖ ≤ (b.coefficient m j lo:ℝ)*A^j := by
    have hh := b.bound_labeled E hRad hPeel (m:=G.natDegree) (by omega) (by omega) ξ hcenter i A hA hU
      lo hstart' hend' (hlo.trans horder) hshare hshare' hrem (by rwa [hdeg]) j (by omega)
    rwa [labeledPolynomial_of_enumeration G hG ξ hξ,hdeg] at hh
  have hprev (j : ℕ) (hj : 0 < j) (hjm : j ≤ m) (hknown : j < old.size) :
      ‖G.coeff (m-j)‖ ≤ (descentEntry old j:ℝ)/(descentChooseRatio n m j:ℝ) := by
    have hh := hold j hj hknown
    rw [descent_derivative_ratio F n s.k j hd (by omega) hjm] at hh
    apply (le_div_iff₀ (descent_choose_ratio_pos n m j (Nat.sub_le _ _) hjm)).mpr
    simpa only [mul_comm] using hh
  have hAS := b.bound_scale n m old lo line s.sample s.gain hl he'
    (Rat.cast_pos.mpr hsc) G hG hdeg (ξ i) (root_enumeration_eval_eq_zero G ξ hξ i)
    A hA hstart' hend' hid (fun j _ => hnew j) hprev hchoice
  intro j hj hjend
  have hjm : j ≤ m := by rw [hsize] at hjend; exact Nat.le_of_lt_succ hjend
  by_cases hone : j=1
  · subst j
    rw [show F.coeff (n-1)=0 by simpa only [IsCentered,hd] using hc,norm_zero]
    unfold descentEntry
    positivity
  have hj₂ : 2 ≤ j := by omega
  have hfinal := hafter ⟨j-2,by change j-2 < m-1; omega⟩
  dsimp only at hfinal
  rw [Nat.sub_add_cancel hj₂] at hfinal
  apply le_trans _ ((Rat.cast_le (K:=ℝ)).mpr hfinal)
  have hc₀ : 0 ≤ (b.coefficient m j lo:ℝ) := by
    by_contra! hneg
    exact (not_lt_of_ge ((norm_nonneg _).trans (hnew j hjm)))
      (mul_neg_of_neg_of_pos hneg (pow_pos hA j))
  have hfresh : ‖F.coeff (n-j)‖ ≤ (descentChooseRatio n m j:ℝ)*(b.coefficient m j lo:ℝ)*(b.scale:ℝ)^j := by
    rw [descent_derivative_ratio F n s.k j hd (by omega) hjm,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hnew j hjm).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.le hAS j) hc₀))
      (descent_choose_ratio_pos n m j (Nat.sub_le _ _) hjm).le
  unfold DescentRadiusBand.nextCap
  split_ifs with hjold
  · rw [Rat.cast_min]
    exact le_min (hold j hj hjold) (by push_cast; exact hfresh)
  · push_cast
    exact hfresh
end
end EHP.Certificates
section
namespace EHP.Certificates.ConditionalDescent
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def bounds14_9 : Array ℕ := #[100000000000000, 0, 167084414578211, 187865579380947, 211475572088739, 90328820928783]
def step14_9 : ConditionalDescentStep :=
  ⟨9, 10450124619293/100000000000000, 251273763/250000000, bounds14_9, [⟨1/128,0/1,1/1,449717/1000000⟩, ⟨1/64,0/1,1/1,1124793/2500000⟩, ⟨3/128,0/1,1/1,4501177/10000000⟩, ⟨1/32,0/1,1/1,2251591/5000000⟩, ⟨5/128,0/1,1/1,450519/1000000⟩, ⟨3/64,0/1,1/1,2817/6250⟩, ⟨7/128,0/1,1/1,4509211/10000000⟩, ⟨1/16,0/1,1/1,563903/1250000⟩, ⟨9/128,0/1,1/1,4513239/10000000⟩, ⟨5/64,0/1,1/1,903051/2000000⟩, ⟨11/128,0/1,1/1,2258637/5000000⟩, ⟨3/32,0/1,1/1,2259647/5000000⟩, ⟨13/128,0/1,1/1,1130329/2500000⟩, ⟨7/64,0/1,1/1,226167/500000⟩, ⟨15/128,0/1,1/1,2262683/5000000⟩, ⟨1/8,0/1,1/1,4527393/10000000⟩, ⟨17/128,0/1,1/1,2264711/5000000⟩, ⟨9/64,0/1,1/1,2265727/5000000⟩, ⟨19/128,0/1,1/1,2266743/5000000⟩, ⟨5/32,0/1,1/1,4535521/10000000⟩, ⟨21/128,0/1,1/1,2268779/5000000⟩, ⟨11/64,0/1,1/1,1134899/2500000⟩, ⟨23/128,0/1,1/1,4541637/10000000⟩, ⟨3/16,0/1,1/1,4543679/10000000⟩, ⟨25/128,0/1,1/1,4545723/10000000⟩, ⟨13/64,0/1,1/1,568471/1250000⟩, ⟨27/128,0/1,1/1,568727/1250000⟩, ⟨7/32,0/1,1/1,910373/2000000⟩, ⟨29/128,1/50,4998701/5000000,4553917/10000000⟩, ⟨15/64,1/50,9990021/10000000,455597/1000000⟩, ⟨31/128,1/50,9982639/10000000,182321/400000⟩, ⟨1/4,1/50,4987629/5000000,2280041/5000000⟩, ⟨33/128,1/25,9967673/10000000,4562141/10000000⟩, ⟨17/64,1/25,4976821/5000000,4564201/10000000⟩, ⟨35/128,1/25,9939611/10000000,570783/1250000⟩, ⟨9/32,1/25,496279/500000,571041/1250000⟩, ⟨37/128,1/25,9911549/10000000,2285197/5000000⟩, ⟨19/64,3/50,1978863/2000000,2286231/5000000⟩, ⟨39/128,3/50,9874207/10000000,1143633/2500000⟩, ⟨5/16,3/50,9854099/10000000,1144151/2500000⟩, ⟨41/128,3/50,1229249/1250000,2289339/5000000⟩, ⟨21/64,3/50,2453471/2500000,4580753/10000000⟩, ⟨43/128,2/25,1957757/2000000,4582831/10000000⟩, ⟨11/32,2/25,2440763/2500000,458491/1000000⟩, ⟨45/128,2/25,9737319/10000000,4586991/10000000⟩, ⟨23/64,2/25,4855793/5000000,2294537/5000000⟩, ⟨47/128,1/10,484251/500000,4591159/10000000⟩, ⟨3/8,1/10,4827009/5000000,2296623/5000000⟩, ⟨49/128,1/10,1202877/1250000,919067/2000000⟩, ⟨25/64,1/10,4796007/5000000,2298713/5000000⟩, ⟨51/128,1/10,2390253/2500000,2299759/5000000⟩, ⟨13/32,3/25,9528083/10000000,4601613/10000000⟩, ⟨53/128,3/25,2373023/2500000,4603709/10000000⟩, ⟨27/64,3/25,9456101/10000000,4605807/10000000⟩, ⟨55/128,3/25,942011/1000000,1151977/2500000⟩, ⟨7/16,3/25,4692059/5000000,461001/1000000⟩, ⟨57/128,7/50,1869037/2000000,2306057/5000000⟩, ⟨29/64,7/50,4652211/5000000,230711/500000⟩, ⟨59/128,7/50,463183/500000,577041/1250000⟩, ⟨15/32,7/50,9222897/10000000,2309219/5000000⟩, ⟨61/128,7/50,4591067/5000000,4620549/10000000⟩, ⟨31/64,4/25,2284317/2500000,4622663/10000000⟩, ⟨63/128,4/25,9091899/10000000,4624779/10000000⟩, ⟨1/2,4/25,9046531/10000000,289181/625000⟩, ⟨65/128,4/25,4500581/5000000,578627/1250000⟩, ⟨33/64,9/50,1790937/2000000,4631137/10000000⟩, ⟨67/128,9/50,69569/78125,4633261/10000000⟩, ⟨17/32,9/50,442749/500000,2317693/5000000⟩, ⟨69/128,9/50,8805127/10000000,4637513/10000000⟩, ⟨35/64,9/50,4377637/5000000,2319821/5000000⟩, ⟨71/128,1/5,8702257/10000000,2320887/5000000⟩, ⟨9/16,1/5,2162001/2500000,4643907/10000000⟩, ⟨73/128,1/5,55/64,2323021/5000000⟩, ⟨37/64,1/5,8539497/10000000,4648179/10000000⟩, ⟨75/128,11/50,8483787/10000000,2325159/5000000⟩, ⟨19/32,11/50,8425183/10000000,4652459/10000000⟩, ⟨77/128,11/50,8366579/10000000,2327301/5000000⟩, ⟨39/64,11/50,4153987/5000000,4656747/10000000⟩, ⟨79/128,6/25,8248859/10000000,2329447/5000000⟩, ⟨5/8,6/25,8185923/10000000,4661043/10000000⟩, ⟨81/128,6/25,8122987/10000000,2331597/5000000⟩, ⟨41/64,6/25,161201/200000,4665347/10000000⟩, ⟨83/128,13/50,3998369/5000000,2333751/5000000⟩, ⟨21/32,13/50,396473/500000,4669659/10000000⟩, ⟨85/128,13/50,7862183/10000000,2335909/5000000⟩, ⟨43/64,13/50,1558981/2000000,2336989/5000000⟩, ⟨87/128,7/25,3863257/5000000,4676141/10000000⟩, ⟨11/16,7/25,3827429/5000000,2339153/5000000⟩, ⟨89/128,7/25,7583203/10000000,4680473/10000000⟩, ⟨45/64,7/25,7511547/10000000,2341321/5000000⟩, ⟨91/128,3/10,1487419/2000000,4684813/10000000⟩, ⟨23/32,3/10,7360999/10000000,2343493/5000000⟩, ⟨93/128,3/10,7284903/10000000,4689161/10000000⟩, ⟨47/64,8/25,3603909/5000000,2345669/5000000⟩, ⟨95/128,8/25,7127193/10000000,4693517/10000000⟩, ⟨3/4,8/25,7046569/10000000,2347849/5000000⟩, ⟨97/128,17/50,1393169/2000000,4697881/10000000⟩, ⟨49/64,17/50,3440289/5000000,2350033/5000000⟩, ⟨99/128,17/50,6795311/10000000,4702253/10000000⟩, ⟨25/32,9/25,1341973/2000000,2352221/5000000⟩, ⟨101/128,9/25,3309907/5000000,4706633/10000000⟩, ⟨51/64,9/25,3264881/5000000,2354413/5000000⟩, ⟨103/128,19/50,6438413/10000000,2355511/5000000⟩, ⟨13/16,19/50,3171703/5000000,4713219/10000000⟩, ⟨105/128,19/50,15621/25000,2357709/5000000⟩, ⟨53/64,2/5,76873/125000,235881/500000⟩, ⟨107/128,2/5,75621/125000,4719823/10000000⟩, ⟨27/32,21/50,2973917/5000000,4722029/10000000⟩, ⟨109/128,21/50,5842287/10000000,1181059/2500000⟩, ⟨55/64,11/25,2868021/5000000,2363223/5000000⟩, ⟨111/128,11/25,5624839/10000000,2364329/5000000⟩, ⟨7/8,23/50,689121/1250000,4730871/10000000⟩, ⟨113/128,23/50,5395801/10000000,4733087/10000000⟩, ⟨57/64,12/25,5276937/10000000,947061/2000000⟩, ⟨115/128,12/25,1288363/2500000,189501/400000⟩, ⟨29/32,1/2,2513021/5000000,4739747/10000000⟩, ⟨117/128,13/25,611937/1250000,4741971/10000000⟩, ⟨59/64,13/25,47581/100000,2372099/5000000⟩, ⟨119/128,27/50,288481/625000,2373213/5000000⟩, ⟨15/16,14/25,2233709/5000000,4748657/10000000⟩, ⟨121/128,29/50,4311891/10000000,4750889/10000000⟩, ⟨61/64,3/5,4147519/10000000,1188281/2500000⟩, ⟨123/128,31/50,1986209/5000000,4755361/10000000⟩, ⟨31/32,16/25,3784333/10000000,4757599/10000000⟩, ⟨125/128,33/50,3580519/10000000,29749/62500⟩, ⟨63/64,7/10,209447/625000,1190521/2500000⟩, ⟨127/128,37/50,3086757/10000000,4764329/10000000⟩, ⟨1/1,41/50,2752223/10000000,297911/625000⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem checked14_9 : (step14_9).valid 14 #[] (33/40) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step14_9, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def bounds14_8 : Array ℕ := #[100000000000000, 0, 101660911415416, 80937881136585, 101872975887925, 37937349515751, 10199629540504]
def step14_8 : ConditionalDescentStep :=
  ⟨8, 15892144209013/100000000000000, 1006454531/1000000000, bounds14_8, [⟨1/128,0/1,1/1,4492133/10000000⟩, ⟨1/64,0/1,1/1,4495171/10000000⟩, ⟨3/128,0/1,1/1,2249107/5000000⟩, ⟨1/32,0/1,1/1,2250631/5000000⟩, ⟨5/128,0/1,1/1,4504313/10000000⟩, ⟨3/64,0/1,1/1,563421/1250000⟩, ⟨7/128,0/1,1/1,1127607/2500000⟩, ⟨1/16,0/1,1/1,1128373/2500000⟩, ⟨9/128,0/1,1/1,4516559/10000000⟩, ⟨5/64,0/1,1/1,282477/625000⟩, ⟨11/128,0/1,1/1,1130677/2500000⟩, ⟨3/32,0/1,1/1,1131447/2500000⟩, ⟨13/128,0/1,1/1,4528873/10000000⟩, ⟨7/64,0/1,1/1,2265981/5000000⟩, ⟨15/128,0/1,1/1,907011/2000000⟩, ⟨1/8,0/1,1/1,567269/1250000⟩, ⟨17/128,0/1,1/1,2270627/5000000⟩, ⟨9/64,0/1,1/1,4544359/10000000⟩, ⟨19/128,0/1,1/1,4547469/10000000⟩, ⟨5/32,0/1,1/1,568823/1250000⟩, ⟨21/128,0/1,1/1,2276851/5000000⟩, ⟨11/64,0/1,1/1,182273/400000⟩, ⟨23/128,0/1,1/1,284997/625000⟩, ⟨3/16,0/1,1/1,4563083/10000000⟩, ⟨25/128,1/50,4997681/5000000,4566219/10000000⟩, ⟨13/64,1/50,4993333/5000000,4569359/10000000⟩, ⟨27/128,1/50,9977969/10000000,4572503/10000000⟩, ⟨7/32,1/50,1246159/1250000,1143913/2500000⟩, ⟨29/128,1/50,77817/78125,915761/2000000⟩, ⟨15/64,1/25,4972331/5000000,2290981/5000000⟩, ⟨31/128,1/25,4964193/5000000,1146281/2500000⟩, ⟨1/4,1/25,991211/1000000,458829/1000000⟩, ⟨33/128,1/25,4947917/5000000,4591461/10000000⟩, ⟨17/64,3/50,1975757/2000000,918927/2000000⟩, ⟨35/128,3/50,985577/1000000,919563/2000000⟩, ⟨9/32,3/50,4916377/5000000,2300499/5000000⟩, ⟨37/128,3/50,9809739/10000000,2302093/5000000⟩, ⟨19/64,3/50,9786723/10000000,4607379/10000000⟩, ⟨39/128,2/25,9763199/10000000,288161/625000⟩, ⟨5/16,2/25,2433521/2500000,4613777/10000000⟩, ⟨41/128,2/25,9704969/10000000,4616983/10000000⟩, ⟨21/64,2/25,1935171/2000000,4620193/10000000⟩, ⟨43/128,2/25,482337/500000,288963/625000⟩, ⟨11/32,2/25,76941/80000,4626627/10000000⟩, ⟨45/128,1/10,4791667/5000000,4629851/10000000⟩, ⟨23/64,1/10,2387153/2500000,4633079/10000000⟩, ⟨47/128,1/10,9513889/10000000,4636311/10000000⟩, ⟨3/8,1/10,9479167/10000000,4639549/10000000⟩, ⟨49/128,1/10,1888889/2000000,464279/1000000⟩, ⟨25/64,3/25,9406073/10000000,4646037/10000000⟩, ⟨51/128,3/25,9366123/10000000,4649287/10000000⟩, ⟨13/32,3/25,2331543/2500000,4652543/10000000⟩, ⟨53/128,3/25,4643111/5000000,4655803/10000000⟩, ⟨27/64,3/25,144473/156250,4659067/10000000⟩, ⟨55/128,7/50,4602001/5000000,72849/156250⟩, ⟨7/16,7/50,1831823/2000000,466561/1000000⟩, ⟨57/128,7/50,2278557/2500000,583611/1250000⟩, ⟨29/64,7/50,453467/500000,4672171/10000000⟩, ⟨59/128,7/50,9024453/10000000,2337729/5000000⟩, ⟨15/32,4/25,359127/400000,3743/8000⟩, ⟨61/128,4/25,2232143/2500000,4682047/10000000⟩, ⟨31/64,4/25,8878969/10000000,1171337/2500000⟩, ⟨63/128,4/25,4414683/5000000,2344327/5000000⟩, ⟨1/2,4/25,4389881/5000000,938393/2000000⟩, ⟨65/128,9/50,436457/500000,4695281/10000000⟩, ⟨33/64,9/50,1084373/1250000,4698601/10000000⟩, ⟨67/128,9/50,2155207/2500000,188077/400000⟩, ⟨17/32,9/50,8566673/10000000,941051/2000000⟩, ⟨69/128,9/50,8512517/10000000,4708589/10000000⟩, ⟨35/64,1/5,1057129/1250000,588991/1250000⟩, ⟨71/128,1/5,4199219/5000000,589409/1250000⟩, ⟨9/16,1/5,2084961/2500000,235931/500000⟩, ⟨73/128,1/5,53/64,4721973/10000000⟩, ⟨37/64,1/5,8222657/10000000,4725331/10000000⟩, ⟨75/128,11/50,8161631/10000000,2364347/5000000⟩, ⟨19/32,11/50,8098673/10000000,2366031/5000000⟩, ⟨77/128,11/50,1607143/2000000,2367717/5000000⟩, ⟨39/64,11/50,7972757/10000000,4738811/10000000⟩, ⟨79/128,6/25,7909689/10000000,4742193/10000000⟩, ⟨5/8,6/25,1568481/2000000,237279/500000⟩, ⟨81/128,6/25,97189/125000,4748971/10000000⟩, ⟨41/64,6/25,1541567/2000000,297023/625000⟩, ⟨83/128,6/25,7640551/10000000,4755769/10000000⟩, ⟨21/32,13/50,7570139/10000000,190367/400000⟩, ⟨85/128,13/50,1874633/2500000,2381293/5000000⟩, ⟨43/64,13/50,297077/400000,2383001/5000000⟩, ⟨87/128,13/50,3677659/5000000,4769423/10000000⟩, ⟨11/16,7/25,455051/625000,4772849/10000000⟩, ⟨89/128,7/25,3602431/5000000,119407/250000⟩, ⟨45/64,7/25,7128907/10000000,1194929/2500000⟩, ⟨91/128,7/25,881619/1250000,1195789/2500000⟩, ⟨23/32,3/10,1394643/2000000,2393301/5000000⟩, ⟨93/128,3/10,3446429/5000000,1197513/2500000⟩, ⟨47/64,3/10,109/160,1198377/2500000⟩, ⟨95/128,8/25,673077/1000000,599621/1250000⟩, ⟨3/4,8/25,830741/1250000,2400217/5000000⟩, ⟨97/128,8/25,3280543/5000000,75061/156250⟩, ⟨49/64,17/50,6476221/10000000,240369/500000⟩, ⟨99/128,17/50,1277357/2000000,240543/500000⟩, ⟨25/32,17/50,6297349/10000000,2407173/5000000⟩, ⟨101/128,17/50,6207913/10000000,4817837/10000000⟩, ⟨51/64,9/25,6113979/10000000,1205333/2500000⟩, ⟨103/128,9/25,6019811/10000000,4824833/10000000⟩, ⟨13/16,19/50,5924987/10000000,4828339/10000000⟩, ⟨105/128,19/50,2912959/5000000,96637/200000⟩, ⟨53/64,19/50,114537/200000,2417683/5000000⟩, ⟨107/128,2/5,9/16,4838887/10000000⟩, ⟨27/32,2/5,2760417/5000000,2421207/5000000⟩, ⟨109/128,21/50,270787/500000,969189/2000000⟩, ⟨55/64,21/50,1326561/2500000,2424741/5000000⟩, ⟨111/128,11/25,1299177/2500000,151657/312500⟩, ⟨7/8,11/25,5081613/10000000,4856571/10000000⟩, ⟨113/128,23/50,496633/1000000,4860123/10000000⟩, ⟨57/64,23/50,4845329/10000000,15199/31250⟩, ⟨115/128,12/25,4722851/10000000,4867243/10000000⟩, ⟨29/32,12/25,4595589/10000000,4870811/10000000⟩, ⟨117/128,1/2,2232143/5000000,304649/625000⟩, ⟨59/64,13/25,1082357/2500000,2438981/5000000⟩, ⟨119/128,13/25,4188369/10000000,2440773/5000000⟩, ⟨15/16,27/50,2020601/5000000,2442567/5000000⟩, ⟨121/128,14/25,97189/250000,611091/1250000⟩, ⟨61/64,29/50,1862981/5000000,611541/1250000⟩, ⟨123/128,3/5,27771/78125,4895933/10000000⟩, ⟨31/32,31/50,3371711/10000000,4899543/10000000⟩, ⟨125/128,33/50,126881/400000,2451579/5000000⟩, ⟨63/64,7/10,2951389/10000000,4906779/10000000⟩, ⟨127/128,37/50,2695377/10000000,982081/2000000⟩, ⟨1/1,4/5,19/80,1228509/2500000⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem checked14_8 : (step14_8).valid 14 bounds14_9 (33/40) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step14_8, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def bounds14_7 : Array ℕ := #[100000000000000, 0, 71083152489361, 48406902143244, 44877691928531, 18972395567960, 4405706469875, 779903695247]
def step14_7 : ConditionalDescentStep :=
  ⟨7, 12131744222157/50000000000000, 1008442061/1000000000, bounds14_7, [⟨1/128,0/1,1/1,4484867/10000000⟩, ⟨1/64,0/1,1/1,4489493/10000000⟩, ⟨3/128,0/1,1/1,4494129/10000000⟩, ⟨1/32,0/1,1/1,179951/400000⟩, ⟨5/128,0/1,1/1,450343/1000000⟩, ⟨3/64,0/1,1/1,901619/2000000⟩, ⟨7/128,0/1,1/1,4512769/10000000⟩, ⟨1/16,0/1,1/1,4517453/10000000⟩, ⟨9/128,0/1,1/1,4522147/10000000⟩, ⟨5/64,0/1,1/1,90537/200000⟩, ⟨11/128,0/1,1/1,1132891/2500000⟩, ⟨3/32,0/1,1/1,4536287/10000000⟩, ⟨13/128,0/1,1/1,227051/500000⟩, ⟨7/64,0/1,1/1,4545763/10000000⟩, ⟨15/128,0/1,1/1,1137629/2500000⟩, ⟨1/8,0/1,1/1,4555279/10000000⟩, ⟨17/128,0/1,1/1,1140013/2500000⟩, ⟨9/64,0/1,1/1,2282417/5000000⟩, ⟨19/128,0/1,1/1,4569627/10000000⟩, ⟨5/32,0/1,1/1,457443/1000000⟩, ⟨21/128,0/1,1/1,4579243/10000000⟩, ⟨11/64,1/50,9994819/10000000,2292033/5000000⟩, ⟨23/128,1/50,4992427/5000000,45889/100000⟩, ⟨3/16,1/50,9974889/10000000,4593743/10000000⟩, ⟨25/128,1/50,2491231/2500000,4598597/10000000⟩, ⟨13/64,1/50,9954959/10000000,4603461/10000000⟩, ⟨27/128,1/25,9938887/10000000,288021/625000⟩, ⟨7/32,1/25,992051/1000000,230661/500000⟩, ⟨29/128,1/25,4951067/5000000,923623/2000000⟩, ⟨15/64,1/25,4941879/5000000,4623021/10000000⟩, ⟨31/128,1/25,4932691/5000000,4627937/10000000⟩, ⟨1/4,3/50,4921313/5000000,4632863/10000000⟩, ⟨33/128,3/50,9816959/10000000,23189/50000⟩, ⟨17/64,3/50,2447823/2500000,4642747/10000000⟩, ⟨35/128,3/50,125/128,929541/2000000⟩, ⟨9/32,3/50,9739959/10000000,2326337/5000000⟩, ⟨37/128,2/25,4856419/5000000,4657653/10000000⟩, ⟨19/64,2/25,9680707/10000000,4662643/10000000⟩, ⟨39/128,2/25,150759/156250,4667643/10000000⟩, ⟨5/16,2/25,2404111/2500000,934531/2000000⟩, ⟨41/128,2/25,9584313/10000000,4677677/10000000⟩, ⟨21/64,2/25,4776091/5000000,468271/1000000⟩, ⟨43/128,1/10,475803/500000,4687753/10000000⟩, ⟨11/32,1/10,4739041/5000000,586601/1250000⟩, ⟨45/128,1/10,1888021/2000000,2348937/5000000⟩, ⟨23/64,1/10,9402127/10000000,94059/200000⟩, ⟨47/128,1/10,187283/200000,4708037/10000000⟩, ⟨3/8,3/25,9325863/10000000,294571/625000⟩, ⟨49/128,3/25,4641253/5000000,943649/2000000⟩, ⟨25/64,3/25,9239149/10000000,2361683/5000000⟩, ⟨51/128,3/25,574737/625000,2364249/5000000⟩, ⟨13/32,3/25,1830487/2000000,4733641/10000000⟩, ⟨53/128,3/25,4554539/5000000,947759/2000000⟩, ⟨27/64,7/50,9063567/10000000,118599/250000⟩, ⟨55/128,7/50,9015183/10000000,4749137/10000000⟩, ⟨7/16,7/50,8966799/10000000,190173/400000⟩, ⟨57/128,7/50,557401/625000,1189881/2500000⟩, ⟨29/64,7/50,554377/625000,2382367/5000000⟩, ⟨59/128,7/50,551353/625000,4769957/10000000⟩, ⟨15/32,4/25,8769133/10000000,477519/1000000⟩, ⟨61/128,4/25,8715987/10000000,956087/2000000⟩, ⟨31/64,4/25,8662841/10000000,1196423/2500000⟩, ⟨63/128,4/25,4304847/5000000,59887/125000⟩, ⟨1/2,4/25,2139137/2500000,59953/125000⟩, ⟨65/128,9/50,265669/312500,4801531/10000000⟩, ⟨33/64,9/50,8443693/10000000,2403417/5000000⟩, ⟨67/128,9/50,8385979/10000000,4812149/10000000⟩, ⟨17/32,9/50,1665653/2000000,192699/400000⟩, ⟨69/128,9/50,165411/200000,2411407/5000000⟩, ⟨35/64,1/5,8212003/10000000,1207041/2500000⟩, ⟨71/128,1/5,4074929/5000000,2416763/5000000⟩, ⟨9/16,1/5,4043857/5000000,48389/100000⟩, ⟨73/128,1/5,8025569/10000000,2422143/5000000⟩, ⟨37/64,1/5,248857/312500,1212421/2500000⟩, ⟨75/128,11/50,1975143/2500000,2427547/5000000⟩, ⟨19/32,11/50,7834087/10000000,1215129/2500000⟩, ⟨77/128,11/50,7767601/10000000,97319/200000⟩, ⟨39/64,11/50,1540223/2000000,4871397/10000000⟩, ⟨79/128,11/50,763463/1000000,609607/1250000⟩, ⟨5/8,6/25,59113/78125,2441163/5000000⟩, ⟨81/128,6/25,3747843/5000000,488781/1000000⟩, ⟨41/64,6/25,7424909/10000000,978661/2000000⟩, ⟨83/128,6/25,7354131/10000000,4898813/10000000⟩, ⟨21/32,6/25,3641677/5000000,4904333/10000000⟩, ⟨85/128,13/50,7208747/10000000,2454933/5000000⟩, ⟨43/64,13/50,7133691/10000000,4915411/10000000⟩, ⟨87/128,13/50,3529317/5000000,4920969/10000000⟩, ⟨11/16,13/50,6983577/10000000,4926539/10000000⟩, ⟨89/128,7/25,6905577/10000000,2466061/5000000⟩, ⟨45/64,7/25,6826221/10000000,2468859/5000000⟩, ⟨91/128,7/25,1349373/2000000,2471663/5000000⟩, ⟨23/32,7/25,6667509/10000000,4948947/10000000⟩, ⟨93/128,3/10,3292411/5000000,4954581/10000000⟩, ⟨47/64,3/10,6501117/10000000,1240057/2500000⟩, ⟨95/128,3/10,6417411/10000000,4965887/10000000⟩, ⟨3/4,8/25,6333099/10000000,124289/250000⟩, ⟨97/128,8/25,1561241/2500000,2488623/5000000⟩, ⟨49/64,8/25,615683/1000000,155717/312500⟩, ⟨99/128,8/25,1213739/2000000,311791/625000⟩, ⟨25/32,17/50,747121/1250000,249719/500000⟩, ⟨101/128,17/50,735537/1250000,2500059/5000000⟩, ⟨51/64,17/50,723953/1250000,5005869/10000000⟩, ⟨103/128,9/25,1139117/2000000,2505817/5000000⟩, ⟨13/16,9/25,2799119/5000000,5017411/10000000⟩, ⟨105/128,9/25,5500891/10000000,2511601/5000000⟩, ⟨53/64,19/50,5399139/10000000,5029007/10000000⟩, ⟨107/128,19/50,5296949/10000000,629353/1250000⟩, ⟨27/32,2/5,1038603/2000000,315041/625000⟩, ⟨109/128,2/5,1017157/2000000,10093/20000⟩, ⟨55/64,21/50,4978479/10000000,5052359/10000000⟩, ⟨111/128,21/50,608247/1250000,5058231/10000000⟩, ⟨7/8,21/50,74273/156250,1266029/2500000⟩, ⟨113/128,11/25,463599/1000000,79219/156250⟩, ⟨57/64,11/25,4517943/10000000,5075929/10000000⟩, ⟨115/128,23/50,4394147/10000000,39702/78125⟩, ⟨29/32,12/25,2134343/5000000,1271949/2500000⟩, ⟨117/128,12/25,4138581/10000000,5093751/10000000⟩, ⟨59/64,1/2,4003907/10000000,127493/250000⟩, ⟨119/128,13/25,773033/2000000,2552851/5000000⟩, ⟨15/16,27/50,465149/1250000,5111699/10000000⟩, ⟨121/128,27/50,3569781/10000000,511771/1000000⟩, ⟨61/64,14/25,1705523/5000000,1024747/2000000⟩, ⟨123/128,29/50,3243583/10000000,2564887/5000000⟩, ⟨31/32,31/50,1531923/5000000,5135827/10000000⟩, ⟨125/128,16/25,1434803/5000000,1028379/2000000⟩, ⟨63/64,17/25,265479/1000000,5147977/10000000⟩, ⟨127/128,18/25,481673/2000000,5154073/10000000⟩, ⟨1/1,4/5,1050647/5000000,645023/1250000⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem checked14_7 : (step14_7).valid 14 bounds14_8 (33/40) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step14_7, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def bounds14_6 : Array ℕ := #[100000000000000, 0, 61066168573872, 38686816257311, 21929108063083, 11539627734521, 2385582401713, 373909505760, 44904724608]
def step14_6 : ConditionalDescentStep :=
  ⟨6, 757123554941/2000000000000, 505757547/500000000, bounds14_6, [⟨1/128,0/1,1/1,4473803/10000000⟩, ⟨1/64,0/1,1/1,4480989/10000000⟩, ⟨3/128,0/1,1/1,4488199/10000000⟩, ⟨1/32,0/1,1/1,561929/1250000⟩, ⟨5/128,0/1,1/1,140709/312500⟩, ⟨3/64,0/1,1/1,281873/625000⟩, ⟨7/128,0/1,1/1,4517271/10000000⟩, ⟨1/16,0/1,1/1,2262299/5000000⟩, ⟨9/128,0/1,1/1,4531949/10000000⟩, ⟨5/64,0/1,1/1,1134831/2500000⟩, ⟨11/128,0/1,1/1,4546723/10000000⟩, ⟨3/32,0/1,1/1,2277073/5000000⟩, ⟨13/128,0/1,1/1,4561593/10000000⟩, ⟨7/64,0/1,1/1,913813/2000000⟩, ⟨15/128,0/1,1/1,4576561/10000000⟩, ⟨1/8,0/1,1/1,2292041/5000000⟩, ⟨17/128,0/1,1/1,4591627/10000000⟩, ⟨9/64,0/1,1/1,2299599/5000000⟩, ⟨19/128,0/1,1/1,4606793/10000000⟩, ⟨5/32,1/50,9991497/10000000,2307207/5000000⟩, ⟨21/128,1/50,2495077/2500000,231103/500000⟩, ⟨11/64,1/50,62307/62500,4629731/10000000⟩, ⟨23/128,1/50,9957931/10000000,1159357/2500000⟩, ⟨3/16,1/50,4973371/5000000,92903/200000⟩, ⟨25/128,1/25,4964193/5000000,2326449/5000000⟩, ⟨13/64,1/25,9908041/10000000,72823/156250⟩, ⟨27/128,1/25,617981/625000,583559/1250000⟩, ⟨7/32,1/25,9867351/10000000,2338149/5000000⟩, ⟨29/128,1/25,4923503/5000000,4684151/10000000⟩, ⟨15/64,3/50,982357/1000000,469203/1000000⟩, ⟨31/128,3/50,391819/400000,939987/2000000⟩, ⟨1/4,3/50,9767381/10000000,4707867/10000000⟩, ⟨33/128,3/50,9739287/10000000,2357913/5000000⟩, ⟨17/64,3/50,9711193/10000000,1180953/2500000⟩, ⟨35/128,3/50,9683099/10000000,189273/400000⟩, ⟨9/32,2/25,9650223/10000000,947973/2000000⟩, ⟨37/128,2/25,1923077/2000000,4747933/10000000⟩, ⟨19/64,2/25,9580547/10000000,1189007/2500000⟩, ⟨39/128,2/25,2386427/2500000,95283/200000⟩, ⟨5/16,2/25,951087/1000000,4772301/10000000⟩, ⟨41/128,2/25,148063/156250,4780479/10000000⟩, ⟨21/64,1/10,377451/400000,2394343/5000000⟩, ⟨43/128,1/10,375817/400000,4796921/10000000⟩, ⟨11/32,1/10,584661/625000,75081/156250⟩, ⟨45/128,1/10,4656863/5000000,1203369/2500000⟩, ⟨23/64,1/10,2318219/2500000,1205449/2500000⟩, ⟨47/128,1/10,9232027/10000000,966029/2000000⟩, ⟨3/8,3/25,2296659/2500000,4838523/10000000⟩, ⟨49/128,3/25,9140317/10000000,484693/1000000⟩, ⟨25/64,3/25,4546999/5000000,4855367/10000000⟩, ⟨51/128,3/25,4523839/5000000,4863833/10000000⟩, ⟨13/32,3/25,9001359/10000000,609041/1250000⟩, ⟨53/128,3/25,55969/62500,4880853/10000000⟩, ⟨27/64,7/50,2226113/2500000,4889409/10000000⟩, ⟨55/128,7/50,4426533/5000000,2448997/5000000⟩, ⟨7/16,7/50,110021/125000,4906609/10000000⟩, ⟨57/128,7/50,4375147/5000000,983051/2000000⟩, ⟨29/64,7/50,2174727/2500000,4923931/10000000⟩, ⟨59/128,7/50,4323761/5000000,2466319/5000000⟩, ⟨15/32,4/25,1718329/2000000,77209/156250⟩, ⟨61/128,4/25,853549/1000000,38673/78125⟩, ⟨31/64,4/25,1059917/1250000,154967/312500⟩, ⟨63/128,4/25,8423181/10000000,155243/312500⟩, ⟨1/2,4/25,8367027/10000000,2488319/5000000⟩, ⟨65/128,9/50,8309951/10000000,4985533/10000000⟩, ⟨33/64,9/50,1649849/2000000,4994459/10000000⟩, ⟨67/128,9/50,8188539/10000000,2501709/5000000⟩, ⟨17/32,9/50,8127833/10000000,626551/1250000⟩, ⟨69/128,9/50,1008391/1250000,5021431/10000000⟩, ⟨35/64,9/50,4003211/5000000,2515243/5000000⟩, ⟨71/128,1/5,7942709/10000000,201583/400000⟩, ⟨9/16,1/5,1575521/2000000,631087/1250000⟩, ⟨73/128,1/5,25/32,101157/200000⟩, ⟨37/64,1/5,1936849/2500000,5067037/10000000⟩, ⟨75/128,1/5,1920573/2500000,2538129/5000000⟩, ⟨19/32,11/50,1523067/2000000,5085513/10000000⟩, ⟨77/128,11/50,1886483/2500000,5094801/10000000⟩, ⟨39/64,11/50,747653/1000000,5104123/10000000⟩, ⟨79/128,11/50,7407127/10000000,127837/250000⟩, ⟨5/8,11/50,293509/400000,512287/1000000⟩, ⟨81/128,6/25,7266301/10000000,641537/1250000⟩, ⟨41/64,6/25,449541/625000,1285439/2500000⟩, ⟨83/128,6/25,7119011/10000000,5151251/10000000⟩, ⟨21/32,6/25,3522683/5000000,5160781/10000000⟩, ⟨85/128,6/25,6971721/10000000,5170347/10000000⟩, ⟨43/64,13/50,107727/156250,1294987/2500000⟩, ⟨87/128,13/50,3408329/5000000,324349/625000⟩, ⟨11/16,13/50,6738787/10000000,5199257/10000000⟩, ⟨89/128,13/50,6660917/10000000,2604483/5000000⟩, ⟨45/64,7/25,4113/6250,5218711/10000000⟩, ⟨91/128,7/25,6498687/10000000,5228493/10000000⟩, ⟨23/32,7/25,6416573/10000000,5238311/10000000⟩, ⟨93/128,7/25,316723/500000,2624083/5000000⟩, ⟨47/64,3/10,5/8,5258059/10000000⟩, ⟨95/128,3/10,1232719/2000000,5267989/10000000⟩, ⟨3/4,3/10,6077189/10000000,1319489/2500000⟩, ⟨97/128,3/10,46803/78125,5287961/10000000⟩, ⟨49/64,8/25,5900509/10000000,1059601/2000000⟩, ⟨99/128,8/25,1452433/2500000,2654043/5000000⟩, ⟨25/32,8/25,1143791/2000000,2659103/5000000⟩, ⟨101/128,17/50,1125157/2000000,1332091/2500000⟩, ⟨51/64,17/50,172829/312500,2669281/5000000⟩, ⟨103/128,17/50,543527/1000000,2674399/5000000⟩, ⟨13/16,9/25,2668901/5000000,2679537/5000000⟩, ⟨105/128,9/25,5237927/10000000,536939/1000000⟩, ⟨53/64,9/25,5138051/10000000,1075949/2000000⟩, ⟨107/128,19/50,1006963/2000000,269507/500000⟩, ⟨27/32,19/50,616269/1250000,42192/78125⟩, ⟨109/128,2/5,2412281/5000000,1352763/2500000⟩, ⟨55/64,2/5,4714913/10000000,42356/78125⟩, ⟨111/128,2/5,287829/625000,2716063/5000000⟩, ⟨7/8,21/50,898171/2000000,217709/400000⟩, ⟨113/128,21/50,875197/2000000,1090673/2000000⟩, ⟨57/64,11/25,4256391/10000000,5464047/10000000⟩, ⟨115/128,23/50,4135949/10000000,5474771/10000000⟩, ⟨29/32,23/50,2004893/5000000,5485537/10000000⟩, ⟨117/128,12/25,24259/62500,2748173/5000000⟩, ⟨59/64,12/25,1874559/5000000,5507197/10000000⟩, ⟨119/128,1/2,451389/1250000,5518091/10000000⟩, ⟨15/16,13/25,3468481/10000000,1382257/2500000⟩, ⟨121/128,27/50,3319993/10000000,5540009/10000000⟩, ⟨61/64,14/25,632853/2000000,5551033/10000000⟩, ⟨123/128,29/50,1499859/5000000,2781051/5000000⟩, ⟨31/32,3/5,70613/250000,1114643/2000000⟩, ⟨125/128,16/25,329481/1250000,1396093/2500000⟩, ⟨63/64,33/50,1213497/5000000,2797787/5000000⟩, ⟨127/128,18/25,546949/2500000,5606821/10000000⟩, ⟨1/1,39/50,29547/156250,5618113/10000000⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem checked14_6 : (step14_6).valid 14 bounds14_7 (33/40) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step14_6, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def bounds14_5 : Array ℕ := #[100000000000000, 0, 61066168573872, 38686816257311, 15838195674574, 7069429162780, 2192315208563, 322876672461, 35145805918, 2918824515]
def step14_5 : ConditionalDescentStep :=
  ⟨5, 12326614138003/20000000000000, 50832027/50000000, bounds14_5, [⟨1/128,0/1,1/1,4455677/10000000⟩, ⟨1/64,0/1,1/1,893459/2000000⟩, ⟨3/128,0/1,1/1,4478973/10000000⟩, ⟨1/32,0/1,1/1,561339/1250000⟩, ⟨5/128,0/1,1/1,4502513/10000000⟩, ⟨3/64,0/1,1/1,564297/1250000⟩, ⟨7/128,0/1,1/1,2263151/5000000⟩, ⟨1/16,0/1,1/1,4538291/10000000⟩, ⟨9/128,0/1,1/1,568793/1250000⟩, ⟨5/64,0/1,1/1,4562461/10000000⟩, ⟨11/128,0/1,1/1,4574643/10000000⟩, ⟨3/32,0/1,1/1,458689/1000000⟩, ⟨13/128,0/1,1/1,2299601/5000000⟩, ⟨7/64,0/1,1/1,4611581/10000000⟩, ⟨15/128,0/1,1/1,4624027/10000000⟩, ⟨1/8,0/1,1/1,231827/500000⟩, ⟨17/128,0/1,1/1,4649121/10000000⟩, ⟨9/64,1/50,2498447/2500000,466177/1000000⟩, ⟨19/128,1/50,4990709/5000000,4674489/10000000⟩, ⟨5/32,1/50,9969047/10000000,4687277/10000000⟩, ⟨21/128,1/50,9956677/10000000,940027/2000000⟩, ⟨11/64,1/50,9944307/10000000,589133/1250000⟩, ⟨23/128,1/25,4964193/5000000,295379/625000⟩, ⟨3/16,1/25,9906191/10000000,4739137/10000000⟩, ⟨25/128,1/25,9883997/10000000,4752281/10000000⟩, ⟨13/64,1/25,4930901/5000000,4765499/10000000⟩, ⟨27/128,1/25,1229951/1250000,4778791/10000000⟩, ⟨7/32,1/25,9817413/10000000,4792157/10000000⟩, ⟨29/128,3/50,9789211/10000000,4805597/10000000⟩, ⟨15/64,3/50,9758887/10000000,2409557/5000000⟩, ⟨31/128,3/50,4864281/5000000,4832707/10000000⟩, ⟨1/4,3/50,4849119/5000000,605797/1250000⟩, ⟨33/128,3/50,9667913/10000000,1215031/2500000⟩, ⟨17/64,3/50,9637589/10000000,4873949/10000000⟩, ⟨35/128,2/25,4801001/5000000,4887853/10000000⟩, ⟨9/32,2/25,9564721/10000000,4901837/10000000⟩, ⟨37/128,2/25,119093/125000,4915901/10000000⟩, ⟨19/64,2/25,4745079/5000000,2465023/5000000⟩, ⟨39/128,2/25,9452877/10000000,4944273/10000000⟩, ⟨5/16,2/25,2353899/2500000,2479291/5000000⟩, ⟨41/128,1/10,15/16,2486487/5000000⟩, ⟨21/64,1/10,4665799/5000000,99749/200000⟩, ⟨43/128,1/10,1857639/2000000,500201/1000000⟩, ⟨11/32,1/10,1155599/1250000,313541/625000⟩, ⟨45/128,1/10,9201389/10000000,1257847/2500000⟩, ⟨23/64,1/10,9157987/10000000,2523103/5000000⟩, ⟨47/128,3/25,284793/312500,632639/1250000⟩, ⟨3/8,3/25,9064457/10000000,2538053/5000000⟩, ⟨49/128,3/25,9015539/10000000,509119/1000000⟩, ⟨25/64,3/25,448331/500000,5106363/10000000⟩, ⟨51/128,3/25,8917701/10000000,5121627/10000000⟩, ⟨13/32,3/25,4434391/5000000,5136983/10000000⟩, ⟨53/128,3/25,1102483/1250000,5152431/10000000⟩, ⟨27/64,7/50,547897/625000,1291993/2500000⟩, ⟨55/128,7/50,8712361/10000000,5183607/10000000⟩, ⟨7/16,7/50,8658369/10000000,5199337/10000000⟩, ⟨57/128,7/50,8604377/10000000,5215163/10000000⟩, ⟨29/64,7/50,4275193/5000000,1046217/2000000⟩, ⟨59/128,7/50,4248197/5000000,1049421/2000000⟩, ⟨15/32,4/25,8439067/10000000,657903/1250000⟩, ⟨61/128,4/25,4190163/5000000,5279441/10000000⟩, ⟨31/64,4/25,4160793/5000000,5295759/10000000⟩, ⟨63/128,4/25,1652569/2000000,2656089/5000000⟩, ⟨1/2,4/25,1640821/2000000,53287/100000⟩, ⟨65/128,4/25,2036341/2500000,1336331/2500000⟩, ⟨33/64,9/50,4041743/5000000,1340513/2500000⟩, ⟨67/128,9/50,802023/1000000,2689443/5000000⟩, ⟨17/32,9/50,3978487/5000000,215833/400000⟩, ⟨69/128,9/50,3946859/5000000,676609/1250000⟩, ⟨35/64,9/50,3915231/5000000,2715013/5000000⟩, ⟨71/128,9/50,3883603/5000000,544729/1000000⟩, ⟨9/16,1/5,384991/500000,683083/1250000⟩, ⟨73/128,1/5,1908053/2500000,5482149/10000000⟩, ⟨37/64,1/5,1891151/2500000,2749873/5000000⟩, ⟨75/128,1/5,1874249/2500000,344841/625000⟩, ⟨19/32,1/5,1857347/2500000,5535281/10000000⟩, ⟨77/128,11/50,3679801/5000000,2776611/5000000⟩, ⟨39/64,11/50,1821937/2500000,5571279/10000000⟩, ⟨79/128,11/50,3607947/5000000,2794727/5000000⟩, ⟨5/8,11/50,178601/250000,1401937/2500000⟩, ⟨81/128,11/50,3536093/5000000,2813081/5000000⟩, ⟨41/64,6/25,6998581/10000000,2822349/5000000⟩, ⟨83/128,6/25,346127/500000,1415839/2500000⟩, ⟨21/32,6/25,6846499/10000000,5682137/10000000⟩, ⟨85/128,6/25,3385229/5000000,1425261/2500000⟩, ⟨43/64,6/25,6694417/10000000,5720077/10000000⟩, ⟨87/128,13/50,3307767/5000000,5739237/10000000⟩, ⟨11/16,13/50,261413/400000,5758527/10000000⟩, ⟨89/128,13/50,1613779/2500000,2888973/5000000⟩, ⟨45/64,13/50,6374907/10000000,5797497/10000000⟩, ⟨91/128,7/25,6293403/10000000,290859/500000⟩, ⟨23/32,7/25,6209009/10000000,2918499/5000000⟩, ⟨93/128,7/25,1224923/2000000,5856951/10000000⟩, ⟨47/64,7/25,302011/500000,5877041/10000000⟩, ⟨95/128,3/10,595457/1000000,5897269/10000000⟩, ⟨3/4,3/10,5865941/10000000,5917637/10000000⟩, ⟨97/128,3/10,5777311/10000000,5938147/10000000⟩, ⟨49/64,3/10,2844341/5000000,2979399/5000000⟩, ⟨99/128,8/25,1399331/2500000,2989797/5000000⟩, ⟨25/32,8/25,5504379/10000000,750067/1250000⟩, ⟨101/128,8/25,1082287/2000000,48173/80000⟩, ⟨51/64,17/50,5317159/10000000,6042863/10000000⟩, ⟨103/128,17/50,5219789/10000000,6064251/10000000⟩, ⟨13/16,17/50,5122419/10000000,6085791/10000000⟩, ⟨105/128,9/25,62797/125000,1526871/2500000⟩, ⟨53/64,9/25,196873/400000,6129333/10000000⟩, ⟨107/128,9/25,481989/1000000,3075669/5000000⟩, ⟨27/32,19/50,2357661/5000000,3086751/5000000⟩, ⟨109/128,19/50,1152163/2500000,6195827/10000000⟩, ⟨55/64,2/5,4501489/10000000,6218313/10000000⟩, ⟨111/128,2/5,4389881/10000000,1560241/2500000⟩, ⟨7/8,2/5,2139137/5000000,313189/500000⟩, ⟨113/128,21/50,2081027/5000000,6286763/10000000⟩, ⟨57/64,21/50,2022637/5000000,1577479/2500000⟩, ⟨115/128,11/25,784707/2000000,6333239/10000000⟩, ⟨29/32,23/50,1900263/5000000,49662/78125⟩, ⟨117/128,23/50,3672543/10000000,797551/1250000⟩, ⟨59/64,12/25,885301/2500000,6404257/10000000⟩, ⟨119/128,1/2,109/320,1285657/2000000⟩, ⟨15/16,1/2,209/640,6452493/10000000⟩, ⟨121/128,13/25,97467/312500,1295377/2000000⟩, ⟨61/64,27/50,1482881/5000000,3250731/5000000⟩, ⟨123/128,14/25,2804621/10000000,3263113/5000000⟩, ⟨31/32,3/5,329169/1250000,327559/500000⟩, ⟨125/128,31/50,611947/2500000,263053/400000⟩, ⟨63/64,33/50,3591/16000,103151/156250⟩, ⟨127/128,7/10,2012311/10000000,6627199/10000000⟩, ⟨1/1,39/50,1725539/10000000,6634099/10000000⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem checked14_5 : (step14_5).valid 14 bounds14_6 (33/40) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step14_5, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def bounds14_4 : Array ℕ := #[100000000000000, 0, 61066168573872, 38686816257311, 15838195674574, 7069429162780, 2192315208563, 322876672461, 35145805918, 2918824515, 1686373384]
def step14_4 : ConditionalDescentStep :=
  ⟨4, 53997235410193/50000000000000, 1026171387/1000000000, bounds14_4, [⟨1/128,0/1,1/1,4422759/10000000⟩, ⟨1/64,0/1,1/1,2221427/5000000⟩, ⟨3/128,0/1,1/1,1115783/2500000⟩, ⟨1/32,0/1,1/1,4483597/10000000⟩, ⟨5/128,0/1,1/1,18017/40000⟩, ⟨3/64,0/1,1/1,905019/2000000⟩, ⟨7/128,0/1,1/1,4546133/10000000⟩, ⟨1/16,0/1,1/1,4567367/10000000⟩, ⟨9/128,0/1,1/1,4588801/10000000⟩, ⟨5/64,0/1,1/1,4610437/10000000⟩, ⟨11/128,0/1,1/1,2316139/5000000⟩, ⟨3/32,0/1,1/1,4654327/10000000⟩, ⟨13/128,0/1,1/1,4676587/10000000⟩, ⟨7/64,0/1,1/1,4699061/10000000⟩, ⟨15/128,0/1,1/1,590219/1250000⟩, ⟨1/8,0/1,1/1,4744663/10000000⟩, ⟨17/128,1/50,4993947/5000000,2383899/5000000⟩, ⟨9/64,1/50,4987191/5000000,4791159/10000000⟩, ⟨19/128,1/50,996087/1000000,19259/40000⟩, ⟨5/32,1/50,9947359/10000000,193543/400000⟩, ⟨21/128,1/50,9933847/10000000,4862637/10000000⟩, ⟨11/64,1/25,396561/400000,4886939/10000000⟩, ⟨23/128,1/25,9890089/10000000,982297/2000000⟩, ⟨3/16,1/25,4933077/5000000,123407/250000⟩, ⟨25/128,1/25,9842219/10000000,198453/400000⟩, ⟨13/64,1/25,9818283/10000000,4986627/10000000⟩, ⟨27/128,1/25,2448587/2500000,5012187/10000000⟩, ⟨7/32,3/50,4882003/5000000,5038011/10000000⟩, ⟨29/128,3/50,77853/80000,5064103/10000000⟩, ⟨15/64,3/50,2424811/2500000,2545233/5000000⟩, ⟨31/128,3/50,9666863/10000000,1023421/2000000⟩, ⟨1/4,3/50,4817241/5000000,205761/400000⟩, ⟨33/128,3/50,9602101/10000000,5171229/10000000⟩, ⟨17/64,2/25,4783083/5000000,2599361/5000000⟩, ⟨35/128,2/25,9526669/10000000,5226509/10000000⟩, ⟨9/32,2/25,2371793/2500000,1050919/2000000⟩, ⟨37/128,2/25,377907/400000,1056597/2000000⟩, ⟨19/64,2/25,4704089/5000000,2655841/5000000⟩, ⟨39/128,2/25,9368681/10000000,2670347/5000000⟩, ⟨5/16,2/25,291537/312500,671253/1250000⟩, ⟨41/128,1/10,4641813/5000000,2699839/5000000⟩, ⟨21/64,1/10,9237939/10000000,5429661/10000000⟩, ⟨43/128,1/10,2298063/2500000,5459979/10000000⟩, ⟨11/32,1/10,1829313/2000000,5490637/10000000⟩, ⟨45/128,1/10,4550439/5000000,2760821/5000000⟩, ⟨23/64,1/10,9055191/10000000,5552999/10000000⟩, ⟨47/128,3/25,4503797/5000000,2792357/5000000⟩, ⟨3/8,3/25,1119547/1250000,2808397/5000000⟩, ⟨49/128,3/25,4452579/5000000,1412311/2500000⟩, ⟨25/64,3/25,442697/500000,5682071/10000000⟩, ⟨51/128,3/25,8802721/10000000,2857641/5000000⟩, ⟨13/32,3/25,8751503/10000000,5748883/10000000⟩, ⟨53/128,3/25,1740057/2000000,2891441/5000000⟩, ⟨27/64,7/50,4322681/5000000,2908643/5000000⟩, ⟨55/128,7/50,268409/312500,5852101/10000000⟩, ⟨7/16,7/50,8532813/10000000,735917/1250000⟩, ⟨57/128,7/50,8476539/10000000,5922997/10000000⟩, ⟨29/64,7/50,1052533/1250000,5959093/10000000⟩, ⟨59/128,7/50,836399/1000000,374727/625000⟩, ⟨15/32,4/25,8306499/10000000,6032621/10000000⟩, ⟨61/128,4/25,1030689/1250000,607007/1000000⟩, ⟨31/64,4/25,2046131/2500000,3053993/5000000⟩, ⟨63/128,4/25,8123537/10000000,307319/500000⟩, ⟨1/2,4/25,8062549/10000000,6185259/10000000⟩, ⟨65/128,4/25,4000781/5000000,6224633/10000000⟩, ⟨33/64,9/50,7940503/10000000,6264511/10000000⟩, ⟨67/128,9/50,7875047/10000000,788113/1250000⟩, ⟨17/32,9/50,7809591/10000000,6345821/10000000⟩, ⟨69/128,9/50,968017/1250000,798409/1250000⟩, ⟨35/64,9/50,191967/250000,6429269/10000000⟩, ⟨71/128,9/50,951653/1250000,3235911/5000000⟩, ⟨9/16,1/5,3773717/5000000,6514941/10000000⟩, ⟨73/128,1/5,7477679/10000000,6558639/10000000⟩, ⟨37/64,1/5,296317/400000,6602927/10000000⟩, ⟨75/128,1/5,733817/1000000,3323909/5000000⟩, ⟨19/32,1/5,113569/156250,6693323/10000000⟩, ⟨77/128,1/5,7198661/10000000,1347891/2000000⟩, ⟨39/64,11/50,178171/250000,6786227/10000000⟩, ⟨79/128,11/50,220403/312500,3416827/5000000⟩, ⟨5/8,11/50,872369/1250000,6881747/10000000⟩, ⟨81/128,11/50,431563/625000,6930523/10000000⟩, ⟨41/64,11/50,853883/1250000,1395999/2000000⟩, ⟨83/128,6/25,6755913/10000000,3515089/5000000⟩, ⟨21/32,6/25,83473/125000,55321/78125⟩, ⟨85/128,6/25,6599767/10000000,7132741/10000000⟩, ⟨43/64,6/25,3260847/5000000,7185153/10000000⟩, ⟨87/128,6/25,6443621/10000000,7238341/10000000⟩, ⟨11/16,13/50,318177/500000,3646161/5000000⟩, ⟨89/128,13/50,6281357/10000000,3673557/5000000⟩, ⟨45/64,13/50,6199173/10000000,462671/625000⟩, ⟨91/128,13/50,6116989/10000000,7459207/10000000⟩, ⟨23/32,7/25,3017233/5000000,3758273/5000000⟩, ⟨93/128,7/25,2974077/5000000,7574773/10000000⟩, ⟨47/64,7/25,2930921/5000000,7633909/10000000⟩, ⟨95/128,7/25,5775529/10000000,961747/1250000⟩, ⟨3/4,3/10,1422237/2500000,1938749/2500000⟩, ⟨97/128,3/10,699807/1250000,7816991/10000000⟩, ⟨49/64,3/10,1376991/2500000,3939993/5000000⟩, ⟨99/128,3/10,42324/78125,1986001/2500000⟩, ⟨25/32,8/25,2662599/5000000,800907/1000000⟩, ⟨101/128,8/25,5230443/10000000,2018803/2500000⟩, ⟨51/64,8/25,5135689/10000000,1628491/2000000⟩, ⟨103/128,17/50,2520199/5000000,8210827/10000000⟩, ⟨13/16,17/50,494127/1000000,8280357/10000000⟩, ⟨105/128,17/50,4842141/10000000,334043/400000⟩, ⟨53/64,9/25,4742317/10000000,8423011/10000000⟩, ⟨107/128,9/25,289917/625000,4248099/5000000⟩, ⟨27/32,9/25,1133757/2500000,8570667/10000000⟩, ⟨109/128,19/50,2214549/5000000,8646453/10000000⟩, ⟨55/64,19/50,2160383/5000000,8723591/10000000⟩, ⟨111/128,2/5,4211957/10000000,4349231/5000000⟩, ⟨7/8,2/5,1024683/2500000,4310049/5000000⟩, ⟨113/128,2/5,996377/2500000,8543133/10000000⟩, ⟨57/64,21/50,3867363/10000000,846753/1000000⟩, ⟨115/128,11/25,187437/500000,8393253/10000000⟩, ⟨29/32,11/25,1812491/5000000,2080067/2500000⟩, ⟨117/128,23/50,874811/2500000,8248541/10000000⟩, ⟨59/64,23/50,3369767/10000000,8178041/10000000⟩, ⟨119/128,12/25,808813/2500000,126699/156250⟩, ⟨15/16,1/2,3096591/10000000,8039389/10000000⟩, ⟨121/128,13/25,738153/2500000,7964621/10000000⟩, ⟨61/64,27/50,140101/500000,985967/1250000⟩, ⟨123/128,14/25,2643363/10000000,1953177/2500000⟩, ⟨31/32,29/50,77343/312500,7739547/10000000⟩, ⟨125/128,31/50,2294633/10000000,7668333/10000000⟩, ⟨63/64,16/25,2095661/10000000,3799437/5000000⟩, ⟨127/128,7/10,1869293/10000000,7531039/10000000⟩, ⟨1/1,19/25,1591067/10000000,3727009/5000000⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem checked14_4 : (step14_4).valid 14 bounds14_5 (33/40) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step14_4, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def bounds14_3 : Array ℕ := #[100000000000000, 0, 61066168573872, 38686816257311, 15838195674574, 7069429162780, 2192315208563, 322876672461, 35145805918, 2918824515, 1686373384, 15875197158]
def step14_3 : ConditionalDescentStep :=
  ⟨3, 53877913640793/25000000000000, 523596541/500000000, bounds14_3, [⟨1/128,0/1,1/1,4352787/10000000⟩, ⟨1/64,0/1,1/1,21959/50000⟩, ⟨3/128,0/1,1/1,27697/62500⟩, ⟨1/32,0/1,1/1,1117991/2500000⟩, ⟨5/128,0/1,1/1,4513153/10000000⟩, ⟨3/64,0/1,1/1,4555109/10000000⟩, ⟨7/128,0/1,1/1,4597851/10000000⟩, ⟨1/16,0/1,1/1,4641403/10000000⟩, ⟨9/128,0/1,1/1,4685789/10000000⟩, ⟨5/64,0/1,1/1,4731031/10000000⟩, ⟨11/128,0/1,1/1,1194289/2500000⟩, ⟨3/32,0/1,1/1,1206047/2500000⟩, ⟨13/128,0/1,1/1,1218039/2500000⟩, ⟨7/64,0/1,1/1,38446/78125⟩, ⟨15/128,1/50,9999469/10000000,1242753/2500000⟩, ⟨1/8,1/50,4992427/5000000,125549/250000⟩, ⟨17/128,1/50,9970239/10000000,5073963/10000000⟩, ⟨9/64,1/50,9955623/10000000,2563527/5000000⟩, ⟨19/128,1/50,621313/625000,1295317/2500000⟩, ⟨5/32,1/50,9926393/10000000,5236641/10000000⟩, ⟨21/128,1/25,4952567/5000000,529321/1000000⟩, ⟨11/64,1/25,4939779/5000000,2675507/5000000⟩, ⟨23/128,1/25,9853981/10000000,1082019/2000000⟩, ⟨3/16,1/25,1965681/2000000,170953/312500⟩, ⟨25/128,1/25,2450707/2500000,276613/500000⟩, ⟨13/64,1/25,9777251/10000000,2797717/5000000⟩, ⟨27/128,3/50,389877/400000,1415017/2500000⟩, ⟨7/32,3/50,4856321/5000000,5726213/10000000⟩, ⟨29/128,3/50,4839179/5000000,2896961/5000000⟩, ⟨15/64,3/50,385763/400000,1465813/2500000⟩, ⟨31/128,3/50,9609791/10000000,5934261/10000000⟩, ⟨1/4,3/50,9575507/10000000,600701/1000000⟩, ⟨33/128,2/25,9541063/10000000,3040783/5000000⟩, ⟨17/64,2/25,2374887/2500000,1539499/2500000⟩, ⟨35/128,2/25,591127/625000,6236371/10000000⟩, ⟨9/32,2/25,2354129/2500000,6316767/10000000⟩, ⟨37/128,2/25,15/16,3199631/5000000⟩, ⟨19/64,2/25,1866697/2000000,6483941/10000000⟩, ⟨39/128,2/25,9291969/10000000,6570891/10000000⟩, ⟨5/16,1/10,2312283/2500000,1332041/2000000⟩, ⟨41/128,1/10,9201389/10000000,6751981/10000000⟩, ⟨21/64,1/10,4576823/5000000,85579/125000⟩, ⟨43/128,1/10,9105903/10000000,3471667/5000000⟩, ⟨11/32,1/10,113227/125000,110049/156250⟩, ⟨45/128,1/10,9010417/10000000,142917/200000⟩, ⟨23/64,1/10,4481337/5000000,7251603/10000000⟩, ⟨47/128,3/25,8913353/10000000,3680267/5000000⟩, ⟨3/8,3/25,4430043/5000000,7472787/10000000⟩, ⟨49/128,3/25,8806819/10000000,7588517/10000000⟩, ⟨25/64,3/25,547097/625000,481743/625000⟩, ⟨51/128,3/25,1740057/2000000,313243/400000⟩, ⟨13/32,3/25,4323509/5000000,7958263/10000000⟩, ⟨53/128,3/25,55/64,8089651/10000000⟩, ⟨27/64,7/50,1067311/1250000,8225449/10000000⟩, ⟨55/128,7/50,8480197/10000000,1673177/2000000⟩, ⟨7/16,7/50,4210953/5000000,10639/12500⟩, ⟨57/128,7/50,1672723/2000000,2165413/2500000⟩, ⟨29/64,7/50,2076331/2500000,8817519/10000000⟩, ⟨59/128,7/50,8247033/10000000,4489549/5000000⟩, ⟨15/32,7/50,4094371/5000000,914671/1000000⟩, ⟨61/128,4/25,812729/1000000,9320699/10000000⟩, ⟨31/64,4/25,2016083/2500000,4750717/5000000⟩, ⟨63/128,4/25,4000687/5000000,4844659/5000000⟩, ⟨1/2,4/25,496151/625000,4942391/5000000⟩, ⟨65/128,4/25,3937729/5000000,2017659/2000000⟩, ⟨33/64,4/25,25/32,2575091/2500000⟩, ⟨67/128,9/50,7748531/10000000,526077/500000⟩, ⟨17/32,9/50,3840579/5000000,1344053/1250000⟩, ⟨69/128,9/50,1522757/2000000,10993667/10000000⟩, ⟨35/64,9/50,7546413/10000000,2249197/2000000⟩, ⟨71/128,9/50,11686/15625,2877539/2500000⟩, ⟨9/16,9/50,1852917/2500000,2946759/2500000⟩, ⟨73/128,1/5,47/64,6038783/5000000⟩, ⟨37/64,1/5,909017/1250000,619139/500000⟩, ⟨75/128,1/5,7200521/10000000,635191/500000⟩, ⟨19/32,1/5,7128907/10000000,260839/200000⟩, ⟨77/128,1/5,1764323/2500000,3349643/2500000⟩, ⟨39/64,1/5,3492839/5000000,2755049/2000000⟩, ⟨79/128,11/50,691231/1000000,3412023/2500000⟩, ⟨5/8,11/50,1709141/2500000,13475329/10000000⟩, ⟨81/128,11/50,3380409/5000000,6653443/5000000⟩, ⟨41/64,11/50,417817/625000,13142601/10000000⟩, ⟨83/128,11/50,264373/400000,519293/400000⟩, ⟨21/32,6/25,51039/78125,1282591/1000000⟩, ⟨85/128,6/25,3226587/5000000,633661/500000⟩, ⟨43/64,6/25,1593339/2500000,6262061/5000000⟩, ⟨87/128,6/25,3146769/5000000,3094623/2500000⟩, ⟨11/16,6/25,155343/250000,1223621/1000000⟩, ⟨89/128,13/50,766587/1250000,6048581/5000000⟩, ⟨45/64,13/50,6048823/10000000,5980619/5000000⟩, ⟨91/128,13/50,119299/200000,739271/625000⟩, ⟨23/32,13/50,5881077/10000000,5849177/5000000⟩, ⟨93/128,13/50,1449301/2500000,11571197/10000000⟩, ⟨47/64,7/25,22839/40000,1430847/1250000⟩, ⟨95/128,7/25,2810901/5000000,11325001/10000000⟩, ⟨3/4,7/25,1106771/2000000,11205791/10000000⟩, ⟨97/128,7/25,5445907/10000000,1386133/1250000⟩, ⟨49/64,3/10,5354353/10000000,10974743/10000000⟩, ⟨99/128,3/10,5262277/10000000,2715689/2500000⟩, ⟨25/32,3/10,5170201/10000000,10753031/10000000⟩, ⟨101/128,8/25,5077031/10000000,10645501/10000000⟩, ⟨51/64,8/25,4980743/10000000,105401/100000⟩, ⟨103/128,8/25,2442227/5000000,2087353/2000000⟩, ⟨13/16,17/50,1197029/2500000,5167719/5000000⟩, ⟨105/128,17/50,15/32,5118029/5000000⟩, ⟨53/64,17/50,917377/2000000,2534643/2500000⟩, ⟨107/128,9/25,4485819/10000000,401717/400000⟩, ⟨27/32,9/25,1095183/2500000,4974533/5000000⟩, ⟨109/128,9/25,2137823/5000000,1971389/2000000⟩, ⟨55/64,19/50,2084121/5000000,4883257/5000000⟩, ⟨111/128,19/50,405851/1000000,302429/312500⟩, ⟨7/8,2/5,3947917/10000000,479527/500000⟩, ⟨113/128,2/5,1916667/5000000,9504911/10000000⟩, ⟨57/64,21/50,3718191/10000000,2355199/2500000⟩, ⟨115/128,21/50,3598517/10000000,9338157/10000000⟩, ⟨29/32,11/25,347739/1000000,1851391/2000000⟩, ⟨117/128,11/25,838087/2500000,9177153/10000000⟩, ⟨59/64,23/50,322369/1000000,2274679/2500000⟩, ⟨119/128,12/25,772961/2500000,9018679/10000000⟩, ⟨15/16,12/25,2955073/10000000,8931783/10000000⟩, ⟨121/128,1/2,9/32,2211233/2500000⟩, ⟨61/64,13/25,2664021/10000000,8759983/10000000⟩, ⟨123/128,27/50,62707/250000,347093/400000⟩, ⟨31/32,29/50,2343203/10000000,268651/312500⟩, ⟨125/128,3/5,2165179/10000000,8518389/10000000⟩, ⟨63/64,16/25,1970721/10000000,8441913/10000000⟩, ⟨127/128,17/25,1750301/10000000,8363127/10000000⟩, ⟨1/1,19/25,369807/2500000,1655063/2000000⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem checked14_3 : (step14_3).valid 14 bounds14_4 (33/40) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step14_3, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
def bounds14_2 : Array ℕ := #[100000000000000, 0, 61066168573872, 38686816257311, 15838195674574, 7069429162780, 2192315208563, 322876672461, 35145805918, 2918824515, 1686373384, 15875197158, 11589425022056]
def step14_2 : ConditionalDescentStep :=
  ⟨2, 280951195824479/50000000000000, 138832971/125000000, bounds14_2, [⟨1/128,0/1,1/1,4157903/10000000⟩, ⟨1/64,0/1,1/1,531497/1250000⟩, ⟨3/128,0/1,1/1,4350403/10000000⟩, ⟨1/32,0/1,1/1,556687/1250000⟩, ⟨5/128,0/1,1/1,4561593/10000000⟩, ⟨3/64,0/1,1/1,1168767/2500000⟩, ⟨7/128,0/1,1/1,4794333/10000000⟩, ⟨1/16,0/1,1/1,4919843/10000000⟩, ⟨9/128,0/1,1/1,50521/100000⟩, ⟨5/64,0/1,1/1,1038333/2000000⟩, ⟨11/128,0/1,1/1,133479/250000⟩, ⟨3/32,0/1,1/1,68691/125000⟩, ⟨13/128,0/1,1/1,1132161/2000000⟩, ⟨7/64,0/1,1/1,1459153/2500000⟩, ⟨15/128,1/50,9984527/10000000,6023689/10000000⟩, ⟨1/8,1/50,1993769/2000000,1555789/2500000⟩, ⟨17/128,1/50,4976581/5000000,1287257/2000000⟩, ⟨9/64,1/50,248437/250000,666453/1000000⟩, ⟨19/128,1/50,9921797/10000000,6909559/10000000⟩, ⟨5/32,1/25,9901259/10000000,7173293/10000000⟩, ⟨21/128,1/25,2468533/2500000,3728979/5000000⟩, ⟨11/64,1/25,4923503/5000000,7766151/10000000⟩, ⟨23/128,1/25,9819879/10000000,4050457/5000000⟩, ⟨3/16,1/25,612047/625000,8465837/10000000⟩, ⟨25/128,1/25,125/128,8865187/10000000⟩, ⟨13/64,3/50,9737087/10000000,116301/125000⟩, ⟨27/128,3/50,9701039/10000000,9788693/10000000⟩, ⟨7/32,3/50,966499/1000000,10326563/10000000⟩, ⟨29/128,3/50,4814471/5000000,546349/500000⟩, ⟨15/64,3/50,9592893/10000000,11601527/10000000⟩, ⟨31/128,3/50,1911369/2000000,3091209/2500000⟩, ⟨1/4,3/50,2380199/2500000,13235661/10000000⟩, ⟨33/128,2/25,4740981/5000000,355961/250000⟩, ⟨17/64,2/25,9438599/10000000,7702811/5000000⟩, ⟨35/128,2/25,2348809/2500000,262207/156250⟩, ⟨9/32,2/25,4675937/5000000,18426631/10000000⟩, ⟨37/128,2/25,9308511/10000000,10214873/5000000⟩, ⟨19/64,2/25,9265149/10000000,11460743/5000000⟩, ⟨39/128,2/25,4610893/5000000,26105473/10000000⟩, ⟨5/16,1/10,2294147/2500000,1504987/500000⟩, ⟨41/128,1/10,1825397/2000000,14668243/5000000⟩, ⟨21/64,1/10,9077381/10000000,57227/20000⟩, ⟨43/128,1/10,4513889/5000000,872719/312500⟩, ⟨11/32,1/10,359127/400000,27273867/10000000⟩, ⟨45/128,1/10,2232143/2500000,26651397/10000000⟩, ⟨23/64,1/10,8878969/10000000,81429/31250⟩, ⟨47/128,3/25,441443/500000,1019579/400000⟩, ⟨3/8,3/25,2193439/2500000,997847/400000⟩, ⟨49/128,3/25,8718653/10000000,6106439/2500000⟩, ⟨25/64,3/25,8663549/10000000,11963377/5000000⟩, ⟨51/128,3/25,1721689/2000000,11723919/5000000⟩, ⟨13/32,3/25,8553341/10000000,4597559/2000000⟩, ⟨53/128,3/25,8498237/10000000,2818189/1250000⟩, ⟨27/64,3/25,8443133/10000000,691249/312500⟩, ⟨55/128,7/50,8383309/10000000,10855111/5000000⟩, ⟨7/16,7/50,1040403/1250000,10657701/5000000⟩, ⟨57/128,7/50,8263139/10000000,20934703/10000000⟩, ⟨29/64,7/50,4101527/5000000,1285461/625000⟩, ⟨59/128,7/50,8142969/10000000,20212727/10000000⟩, ⟨15/32,7/50,2020721/2500000,19870109/10000000⟩, ⟨61/128,4/25,320911/400000,19538917/10000000⟩, ⟨31/64,4/25,318323/400000,1921859/1000000⟩, ⟨63/128,4/25,63147/80000,18908599/10000000⟩, ⟨1/2,4/25,313147/400000,4652113/2500000⟩, ⟨65/128,4/25,970497/1250000,9158843/5000000⟩, ⟨33/64,4/25,1924819/2500000,18035869/10000000⟩, ⟨67/128,4/25,477161/625000,17762593/10000000⟩, ⟨17/32,9/50,94603/125000,4374369/2500000⟩, ⟨69/128,9/50,3749591/5000000,17240157/10000000⟩, ⟨35/64,9/50,1857531/2500000,16990297/10000000⟩, ⟨71/128,9/50,3680533/5000000,16747577/10000000⟩, ⟨9/16,9/50,911501/1250000,8255847/5000000⟩, ⟨73/128,9/50,144459/200000,16282363/10000000⟩, ⟨37/64,1/5,7153321/10000000,4014829/2500000⟩, ⟨75/128,1/5,7080079/10000000,7921149/5000000⟩, ⟨19/32,1/5,1751709/2500000,15631067/10000000⟩, ⟨77/128,1/5,3466797/5000000,7712697/5000000⟩, ⟨39/64,1/5,107193/156250,1903133/1250000⟩, ⟨79/128,1/5,678711/1000000,1878733/1250000⟩, ⟨5/8,11/50,1342499/2000000,14839601/10000000⟩, ⟨81/128,11/50,3317589/5000000,14654097/10000000⟩, ⟨41/64,11/50,6557861/10000000,7236587/5000000⟩, ⟨83/128,11/50,1296109/2000000,7148333/5000000⟩, ⟨21/32,11/50,1600807/2500000,3531103/2500000⟩, ⟨85/128,6/25,6325911/10000000,697813/500000⟩, ⟨43/64,6/25,3122289/5000000,2758413/2000000⟩, ⟨87/128,6/25,1232649/2000000,13631689/10000000⟩, ⟨11/16,6/25,760239/1250000,13475001/10000000⟩, ⟨89/128,6/25,6000579/10000000,13321873/10000000⟩, ⟨45/64,13/50,5918727/10000000,3293047/2500000⟩, ⟨91/128,13/50,364587/625000,13025829/10000000⟩, ⟨23/32,13/50,5748057/10000000,6441343/5000000⟩, ⟨93/128,13/50,5662723/10000000,99552/78125⟩, ⟨47/64,13/50,1394347/2500000,6302819/5000000⟩, ⟨95/128,7/25,219567/400000,6235767/5000000⟩, ⟨3/4,7/25,5399817/10000000,6170127/5000000⟩, ⟨97/128,7/25,2655229/5000000,1221171/1000000⟩, ⟨49/64,7/25,5221099/10000000,2417163/2000000⟩, ⟨99/128,3/10,2564369/5000000,1196249/1000000⟩, ⟨25/32,3/10,50353/100000,11841657/10000000⟩, ⟨101/128,3/10,4941861/10000000,293081/250000⟩, ⟨51/64,8/25,605967/1250000,90681/78125⟩, ⟨103/128,8/25,4750131/10000000,2873343/2500000⟩, ⟨13/16,8/25,186101/400000,5690893/5000000⟩, ⟨105/128,8/25,113873/250000,2254469/2000000⟩, ⟨53/64,17/50,890631/2000000,1116499/1000000⟩, ⟨107/128,17/50,2175633/5000000,11059659/10000000⟩, ⟨27/32,9/25,849767/2000000,5478149/5000000⟩, ⟨109/128,9/25,1035629/2500000,10854851/10000000⟩, ⟨55/64,9/25,1009049/2500000,2151053/2000000⟩, ⟨111/128,19/50,3927171/10000000,1065749/1000000⟩, ⟨7/8,19/50,763249/2000000,422459/400000⟩, ⟨113/128,2/5,462963/1250000,418687/400000⟩, ⟨57/64,2/5,3587963/10000000,648409/625000⟩, ⟨115/128,21/50,1735259/5000000,10283539/10000000⟩, ⟨29/32,21/50,3349721/10000000,2548529/2500000⟩, ⟨117/128,11/25,1612953/5000000,5052961/5000000⟩, ⟨59/64,11/25,1549887/5000000,500773/500000⟩, ⟨119/128,23/50,1484003/5000000,9917101/10000000⟩, ⟨15/16,12/25,1416279/5000000,4909933/5000000⟩, ⟨121/128,1/2,673077/2500000,4862293/5000000⟩, ⟨61/64,13/25,1273019/5000000,9631979/10000000⟩, ⟨123/128,27/50,2392401/10000000,9541791/10000000⟩, ⟨31/32,14/25,557469/2500000,1890797/2000000⟩, ⟨125/128,3/5,1027961/5000000,1171053/1250000⟩, ⟨63/64,31/50,932789/5000000,9284937/10000000⟩, ⟨127/128,17/25,1649101/10000000,2297807/2500000⟩, ⟨1/1,19/25,1385551/10000000,4548499/5000000⟩]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem checked14_2 : (step14_2).valid 14 bounds14_3 (33/40) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step14_2, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
end EHP.Certificates.ConditionalDescent
end
open EHP EHP.Certificates EHP.Certificates.ConditionalDescent Polynomial Finset
open scoped ENNReal
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem result : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro F hF hd hc hE
  have hRad := Child0.result
  have hPeel := Child0.result2
  let E : (m : ℕ) → (Fin m → ℂ) → ℝ → Prop := fun m ξ A =>
    (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
      ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖)) ≤ ENNReal.ofReal ((913/500:ℝ)*A)
  have hc' : IsCentered F := by change F.coeff (F.natDegree-1)=0; rwa [hd]
  have hinit : CoefficientsWithin F 14 #[] := by intro j _ hj; simp at hj
  have h9 : CoefficientsWithin F 14 bounds14_9 := by
    obtain ⟨hk,hkn,hmax,he,hg,_,_,_,hgain,hsize,hcover⟩ := checked14_9
    refine propagate_of_witness E hRad hPeel step14_9 14 #[]
      (33/40) (by norm_num) hk (by omega) (by decide) he hg hgain hsize hcover F hF hd hc' ?_ hinit
    obtain ⟨ξ, hξ, i, A, hA, hle, hmax', hEn, hbd⟩ := hE 9 (by decide) (by decide)
    refine ⟨ξ, hξ, i, A, hA, hle, hmax', hEn, ?_⟩
    norm_num [step14_9] at hbd ⊢; linarith
  have h8 : CoefficientsWithin F 14 bounds14_8 := by
    obtain ⟨hk,hkn,hmax,he,hg,_,_,_,hgain,hsize,hcover⟩ := checked14_8
    refine propagate_of_witness E hRad hPeel step14_8 14 bounds14_9
      (33/40) (by norm_num) hk (by omega) (by decide) he hg hgain hsize hcover F hF hd hc' ?_ h9
    obtain ⟨ξ, hξ, i, A, hA, hle, hmax', hEn, hbd⟩ := hE 8 (by decide) (by decide)
    refine ⟨ξ, hξ, i, A, hA, hle, hmax', hEn, ?_⟩
    norm_num [step14_8] at hbd ⊢; linarith
  have h7 : CoefficientsWithin F 14 bounds14_7 := by
    obtain ⟨hk,hkn,hmax,he,hg,_,_,_,hgain,hsize,hcover⟩ := checked14_7
    refine propagate_of_witness E hRad hPeel step14_7 14 bounds14_8
      (33/40) (by norm_num) hk (by omega) (by decide) he hg hgain hsize hcover F hF hd hc' ?_ h8
    obtain ⟨ξ, hξ, i, A, hA, hle, hmax', hEn, hbd⟩ := hE 7 (by decide) (by decide)
    refine ⟨ξ, hξ, i, A, hA, hle, hmax', hEn, ?_⟩
    norm_num [step14_7] at hbd ⊢; linarith
  have h6 : CoefficientsWithin F 14 bounds14_6 := by
    obtain ⟨hk,hkn,hmax,he,hg,_,_,_,hgain,hsize,hcover⟩ := checked14_6
    refine propagate_of_witness E hRad hPeel step14_6 14 bounds14_7
      (33/40) (by norm_num) hk (by omega) (by decide) he hg hgain hsize hcover F hF hd hc' ?_ h7
    obtain ⟨ξ, hξ, i, A, hA, hle, hmax', hEn, hbd⟩ := hE 6 (by decide) (by decide)
    refine ⟨ξ, hξ, i, A, hA, hle, hmax', hEn, ?_⟩
    norm_num [step14_6] at hbd ⊢; linarith
  have h5 : CoefficientsWithin F 14 bounds14_5 := by
    obtain ⟨hk,hkn,hmax,he,hg,_,_,_,hgain,hsize,hcover⟩ := checked14_5
    refine propagate_of_witness E hRad hPeel step14_5 14 bounds14_6
      (33/40) (by norm_num) hk (by omega) (by decide) he hg hgain hsize hcover F hF hd hc' ?_ h6
    obtain ⟨ξ, hξ, i, A, hA, hle, hmax', hEn, hbd⟩ := hE 5 (by decide) (by decide)
    refine ⟨ξ, hξ, i, A, hA, hle, hmax', hEn, ?_⟩
    norm_num [step14_5] at hbd ⊢; linarith
  have h4 : CoefficientsWithin F 14 bounds14_4 := by
    obtain ⟨hk,hkn,hmax,he,hg,_,_,_,hgain,hsize,hcover⟩ := checked14_4
    refine propagate_of_witness E hRad hPeel step14_4 14 bounds14_5
      (33/40) (by norm_num) hk (by omega) (by decide) he hg hgain hsize hcover F hF hd hc' ?_ h5
    obtain ⟨ξ, hξ, i, A, hA, hle, hmax', hEn, hbd⟩ := hE 4 (by decide) (by decide)
    refine ⟨ξ, hξ, i, A, hA, hle, hmax', hEn, ?_⟩
    norm_num [step14_4] at hbd ⊢; linarith
  have h3 : CoefficientsWithin F 14 bounds14_3 := by
    obtain ⟨hk,hkn,hmax,he,hg,_,_,_,hgain,hsize,hcover⟩ := checked14_3
    refine propagate_of_witness E hRad hPeel step14_3 14 bounds14_4
      (33/40) (by norm_num) hk (by omega) (by decide) he hg hgain hsize hcover F hF hd hc' ?_ h4
    obtain ⟨ξ, hξ, i, A, hA, hle, hmax', hEn, hbd⟩ := hE 3 (by decide) (by decide)
    refine ⟨ξ, hξ, i, A, hA, hle, hmax', hEn, ?_⟩
    norm_num [step14_3] at hbd ⊢; linarith
  have h2 : CoefficientsWithin F 14 bounds14_2 := by
    obtain ⟨hk,hkn,hmax,he,hg,_,_,_,hgain,hsize,hcover⟩ := checked14_2
    refine propagate_of_witness E hRad hPeel step14_2 14 bounds14_3
      (33/40) (by norm_num) hk (by omega) (by decide) he hg hgain hsize hcover F hF hd hc' ?_ h3
    obtain ⟨ξ, hξ, i, A, hA, hle, hmax', hEn, hbd⟩ := hE 2 (by decide) (by decide)
    refine ⟨ξ, hξ, i, A, hA, hle, hmax', hEn, ?_⟩
    norm_num [step14_2] at hbd ⊢; linarith
  dsimp only
  intro j hj hjn
  by_cases hlt : j ≤ 12
  · have hsize : bounds14_2.size = 13 := by decide
    have h := h2 (14-j) (by omega) (by rw [hsize]; omega)
    rw [show 14-(14-j)=j by omega] at h
    interval_cases j <;> norm_num [descentEntry,bounds14_2] at h ⊢ <;> linarith
  · have hcz : F.coeff 13=0 := by simpa only using hc
    have : j=13 := by omega
    subst j
    norm_num [hcz]
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end Child2
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := Child2.result
