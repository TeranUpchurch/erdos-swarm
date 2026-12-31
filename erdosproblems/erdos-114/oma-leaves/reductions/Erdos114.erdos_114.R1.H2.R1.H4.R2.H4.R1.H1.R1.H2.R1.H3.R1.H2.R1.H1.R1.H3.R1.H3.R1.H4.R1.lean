import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1

/-!
Split H4 at n = 308.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1

open Polynomial MeasureTheory Filter Metric Set
open scoped ENNReal Topology BigOperators

def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 308 → n ≤ 10 →
    (∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n-1) = 0 →
      Metric.diam (F.eval '' {z | F.derivative.IsRoot z}) = 2 →
      ∀ w u : ℂ, ‖u‖ = 1 →
        F.eval '' {z | F.derivative.IsRoot z} ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ)) →
        (if n = 8 then (77/100:ℝ) else if n = 9 then 41/50 else 841/1000) <
        limUnder atTop (fun R : ℝ => 2*(n:ℝ)*R -
          (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^n)) (R^n)))).toReal)) →
    ∀ F : ℂ → ℂ[X], (∀ t ∈ ball (0:ℂ) 1, (F t).Monic ∧ (F t).natDegree = n ∧ (F t).coeff (n-1) = 0) →
    (∀ (j : ℕ) (t : ℂ), t ∈ ball (0:ℂ) 1 → HasDerivAt (fun u => (F u).coeff j) (((F t)^2 % (F t).derivative).coeff j) t) →
    (∀ z, (F 0).derivative.IsRoot z → ‖(F 0).eval z‖ = 1) →
    ∀ δ : ℝ, δ = Metric.diam ((F 0).eval '' {z | (F 0).derivative.IsRoot z})/2 → 0 < δ →
    ∀ N : ℝ → ℂ → ℝ, N = (fun (r : ℝ) (ξ : ℂ) => (1-r^2)^(-(n:ℝ)⁻¹) *
      ((Erdos114.lemniscateLength (X^n-1)).toReal - (Erdos114.lemniscateLength
      (Polynomial.C ((((1-‖(r:ℂ)*ξ‖^2)^(n:ℝ)⁻¹:ℝ):ℂ)⁻¹ ^ (F ((r:ℂ)*ξ)).natDegree)⁻¹ *
      (F ((r:ℂ)*ξ)).comp (Polynomial.C (((1-‖(r:ℂ)*ξ‖^2)^(n:ℝ)⁻¹:ℝ):ℂ)⁻¹ * X + Polynomial.C 0) -
      Polynomial.C (star ((r:ℂ)*ξ)))).toReal)) →
    ENNReal.ofReal ((if n = 8 then (77/100:ℝ) else if n = 9 then 41/50 else 841/1000)*δ^(n:ℝ)⁻¹*(if n = 8 then 1 + ((n:ℝ)⁻¹) ^ 2 * (1 - δ ^ 2) else 1)) ≤ (∫⁻ ξ, liminf (fun k : ℕ => ENNReal.ofReal (N (1-1/((k:ℝ)+2)) ξ)) atTop ∂((ENNReal.ofReal (2*Real.pi))⁻¹ • (μH[1] : Measure ℂ).restrict (sphere (0:ℂ) 1)))

def H2 : Prop :=
  ∀ n : ℕ, 308 < n → n ≤ 10 →
    (∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n-1) = 0 →
      Metric.diam (F.eval '' {z | F.derivative.IsRoot z}) = 2 →
      ∀ w u : ℂ, ‖u‖ = 1 →
        F.eval '' {z | F.derivative.IsRoot z} ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ)) →
        (if n = 8 then (77/100:ℝ) else if n = 9 then 41/50 else 841/1000) <
        limUnder atTop (fun R : ℝ => 2*(n:ℝ)*R -
          (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^n)) (R^n)))).toReal)) →
    ∀ F : ℂ → ℂ[X], (∀ t ∈ ball (0:ℂ) 1, (F t).Monic ∧ (F t).natDegree = n ∧ (F t).coeff (n-1) = 0) →
    (∀ (j : ℕ) (t : ℂ), t ∈ ball (0:ℂ) 1 → HasDerivAt (fun u => (F u).coeff j) (((F t)^2 % (F t).derivative).coeff j) t) →
    (∀ z, (F 0).derivative.IsRoot z → ‖(F 0).eval z‖ = 1) →
    ∀ δ : ℝ, δ = Metric.diam ((F 0).eval '' {z | (F 0).derivative.IsRoot z})/2 → 0 < δ →
    ∀ N : ℝ → ℂ → ℝ, N = (fun (r : ℝ) (ξ : ℂ) => (1-r^2)^(-(n:ℝ)⁻¹) *
      ((Erdos114.lemniscateLength (X^n-1)).toReal - (Erdos114.lemniscateLength
      (Polynomial.C ((((1-‖(r:ℂ)*ξ‖^2)^(n:ℝ)⁻¹:ℝ):ℂ)⁻¹ ^ (F ((r:ℂ)*ξ)).natDegree)⁻¹ *
      (F ((r:ℂ)*ξ)).comp (Polynomial.C (((1-‖(r:ℂ)*ξ‖^2)^(n:ℝ)⁻¹:ℝ):ℂ)⁻¹ * X + Polynomial.C 0) -
      Polynomial.C (star ((r:ℂ)*ξ)))).toReal)) →
    ENNReal.ofReal ((if n = 8 then (77/100:ℝ) else if n = 9 then 41/50 else 841/1000)*δ^(n:ℝ)⁻¹*(if n = 8 then 1 + ((n:ℝ)⁻¹) ^ 2 * (1 - δ ^ 2) else 1)) ≤ (∫⁻ ξ, liminf (fun k : ℕ => ENNReal.ofReal (N (1-1/((k:ℝ)+2)) ξ)) atTop ∂((ENNReal.ofReal (2*Real.pi))⁻¹ • (μH[1] : Measure ℂ).restrict (sphere (0:ℂ) 1)))

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1.H4 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 308
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
