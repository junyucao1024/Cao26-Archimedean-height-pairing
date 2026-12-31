module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import ArchimedeanHeightPairing.NonHolder.Core

@[expose] public section
noncomputable section

/-!
# The double point and the three blow-up charts
-/

set_option autoImplicit false

namespace ArchimedeanHeightPairing.NonHolder.AppendixC.BlowupI2

open ArchimedeanHeightPairing.NonHolder.Core

def blowupStrictS (s u₁ v₁ : ℂ) : ℂ :=
  v₁ * (v₁ + u₁) - 2 - s * u₁ ^ 3 + s * u₁ + 6 * s ^ 4 - s ^ 10

def AppCA1BlowupI2StepProp : Prop :=
  (∀ u v : ℂ, appCAffineEquation 0 u v = 0 ↔ v ^ 2 + u * v = u ^ 3) ∧
  (∀ s u v : ℂ,
    appCAffineEquation s u v =
      (v * (v + u) - 2 * s ^ 2) + (-u ^ 3 + s ^ 2 * u + 6 * s ^ 6 - s ^ 12)) ∧
  (Matrix.det ![![(-4 : ℂ), 0, 0], ![0, 0, 1], ![0, 1, 2]] = 4) ∧
  (∀ s u₁ v₁ : ℂ, appCAffineEquation s (s * u₁) (s * v₁) = s ^ 2 * blowupStrictS s u₁ v₁) ∧
  (∀ s₂ u v₂ : ℂ, appCAffineEquation (u * s₂) u (u * v₂) = u ^ 2 * blowupStrictU s₂ u v₂) ∧
  (∀ s₃ u₃ v : ℂ, appCAffineEquation (v * s₃) (v * u₃) v = v ^ 2 * blowupStrictV s₃ u₃ v) ∧
  (∀ u₁ v₁ : ℂ, blowupStrictS 0 u₁ v₁ = 0 →
    deriv (fun t => blowupStrictS 0 t v₁) u₁ ≠ 0 ∨
      deriv (fun t => blowupStrictS 0 u₁ t) v₁ ≠ 0) ∧
  (∀ s₂ u v₂ : ℂ, (u = 0 ∨ s₂ = 0) → blowupStrictU s₂ u v₂ = 0 →
    deriv (fun t => blowupStrictU t u v₂) s₂ ≠ 0 ∨
    deriv (fun t => blowupStrictU s₂ t v₂) u ≠ 0 ∨ deriv (fun t => blowupStrictU s₂ u t) v₂ ≠ 0) ∧
  (∀ v₂ : ℂ, (blowupStrictU 0 0 v₂ = 0 ↔ (v₂ = 0 ∨ v₂ = -1)) ∧
    deriv (fun t => blowupStrictU 0 t 0) 0 = -1 ∧ deriv (fun t => blowupStrictU 0 t (-1)) 0 = -1) ∧
  (∀ s₃ u₃ v : ℂ, (v = 0 ∨ s₃ = 0) → blowupStrictV s₃ u₃ v = 0 →
    deriv (fun t => blowupStrictV t u₃ v) s₃ ≠ 0 ∨
    deriv (fun t => blowupStrictV s₃ t v) u₃ ≠ 0 ∨ deriv (fun t => blowupStrictV s₃ u₃ t) v ≠ 0)

/-! ## 1. Nodal Central Fiber & `A_1` Tangent Cone -/

lemma centralFiber_eq_nodalCubic (u v : ℂ) :
    appCAffineEquation 0 u v = 0 ↔ v ^ 2 + u * v = u ^ 3 := by
  unfold appCAffineEquation
  have h :
      v ^ 2 + u * v - (u ^ 3 - (0 : ℂ) ^ 2 * u + (2 * (0 : ℂ) ^ 2 - 6 * (0 : ℂ) ^ 6 + (0 : ℂ) ^ 12)) =
        v ^ 2 + u * v - u ^ 3 := by ring
  rw [h, sub_eq_zero]

lemma appCAffineEquation_tangentCone_decomp (s u v : ℂ) :
    appCAffineEquation s u v =
      (v * (v + u) - 2 * s ^ 2) + (-u ^ 3 + s ^ 2 * u + 6 * s ^ 6 - s ^ 12) := by
  unfold appCAffineEquation
  ring

lemma a1_hessian_det :
    Matrix.det ![![(-4 : ℂ), 0, 0], ![0, 0, 1], ![0, 1, 2]] = 4 := by
  have h := Matrix.det_fin_three
    (![![(-4 : ℂ), 0, 0], ![0, 0, 1], ![0, 1, 2]] : Matrix (Fin 3) (Fin 3) ℂ)
  rw [h]
  norm_num

/-! ## 2. Strict Transform Factorizations in the Three Blow-up Charts -/

lemma strictTransform_sChart (s u₁ v₁ : ℂ) :
    appCAffineEquation s (s * u₁) (s * v₁) = s ^ 2 * blowupStrictS s u₁ v₁ := by
  unfold appCAffineEquation blowupStrictS
  ring

lemma strictTransform_uChart (s₂ u v₂ : ℂ) :
    appCAffineEquation (u * s₂) u (u * v₂) = u ^ 2 * blowupStrictU s₂ u v₂ := by
  unfold appCAffineEquation blowupStrictU
  ring

lemma strictTransform_vChart (s₃ u₃ v : ℂ) :
    appCAffineEquation (v * s₃) (v * u₃) v = v ^ 2 * blowupStrictV s₃ u₃ v := by
  unfold appCAffineEquation blowupStrictV
  ring

/-! ## 3. Exact Partial Derivatives of the Three Strict Transforms -/

lemma hasDerivAt_blowupStrictS_u₁ (u₁ v₁ : ℂ) :
    HasDerivAt (fun t : ℂ => blowupStrictS 0 t v₁) v₁ u₁ := by
  have hfn : (fun t : ℂ => blowupStrictS 0 t v₁) = fun t => v₁ ^ 2 + v₁ * t - 2 := by
    ext t
    unfold blowupStrictS
    ring
  rw [hfn]
  have h1 : HasDerivAt (fun _ : ℂ => v₁ ^ 2) 0 u₁ := hasDerivAt_const u₁ _
  have h2 : HasDerivAt (fun t : ℂ => v₁ * t) (v₁ * 1) u₁ := (hasDerivAt_id u₁).const_mul v₁
  have h3 : HasDerivAt (fun _ : ℂ => (2 : ℂ)) 0 u₁ := hasDerivAt_const u₁ _
  convert (h1.add h2).sub h3 using 1
  ring

lemma deriv_blowupStrictS_u₁ (u₁ v₁ : ℂ) :
    deriv (fun t : ℂ => blowupStrictS 0 t v₁) u₁ = v₁ :=
  (hasDerivAt_blowupStrictS_u₁ u₁ v₁).deriv

lemma hasDerivAt_blowupStrictS_v₁ (u₁ v₁ : ℂ) :
    HasDerivAt (fun t : ℂ => blowupStrictS 0 u₁ t) (2 * v₁ + u₁) v₁ := by
  have hfn : (fun t : ℂ => blowupStrictS 0 u₁ t) = fun t => t ^ 2 + u₁ * t - 2 := by
    ext t
    unfold blowupStrictS
    ring
  rw [hfn]
  have h1 : HasDerivAt (fun t : ℂ => t ^ 2) (2 * v₁ ^ 1) v₁ := hasDerivAt_pow 2 v₁
  have h2 : HasDerivAt (fun t : ℂ => u₁ * t) (u₁ * 1) v₁ := (hasDerivAt_id v₁).const_mul u₁
  have h3 : HasDerivAt (fun _ : ℂ => (2 : ℂ)) 0 v₁ := hasDerivAt_const v₁ _
  convert (h1.add h2).sub h3 using 1
  ring

lemma deriv_blowupStrictS_v₁ (u₁ v₁ : ℂ) :
    deriv (fun t : ℂ => blowupStrictS 0 u₁ t) v₁ = 2 * v₁ + u₁ :=
  (hasDerivAt_blowupStrictS_v₁ u₁ v₁).deriv

lemma hasDerivAt_blowupStrictU_s₂ (s₂ u v₂ : ℂ) :
    HasDerivAt (fun t : ℂ => blowupStrictU t u v₂)
      (-4 * s₂ + 2 * u * s₂ + 36 * u ^ 4 * s₂ ^ 5 - 12 * u ^ 10 * s₂ ^ 11) s₂ := by
  unfold blowupStrictU
  have h0 : HasDerivAt (fun _ : ℂ => v₂ * (v₂ + 1)) 0 s₂ := hasDerivAt_const s₂ _
  have h1 : HasDerivAt (fun t : ℂ => 2 * t ^ 2) (2 * (2 * s₂ ^ 1)) s₂ :=
    ((hasDerivAt_pow 2 s₂).const_mul (2 : ℂ))
  have h2 : HasDerivAt (fun _ : ℂ => u) 0 s₂ := hasDerivAt_const s₂ u
  have h3 : HasDerivAt (fun t : ℂ => u * t ^ 2) (u * (2 * s₂ ^ 1)) s₂ :=
    ((hasDerivAt_pow 2 s₂).const_mul u)
  have h4 : HasDerivAt (fun t : ℂ => 6 * u ^ 4 * t ^ 6) (6 * u ^ 4 * (6 * s₂ ^ 5)) s₂ :=
    ((hasDerivAt_pow 6 s₂).const_mul (6 * u ^ 4))
  have h5 : HasDerivAt (fun t : ℂ => u ^ 10 * t ^ 12) (u ^ 10 * (12 * s₂ ^ 11)) s₂ :=
    ((hasDerivAt_pow 12 s₂).const_mul (u ^ 10))
  convert (((((h0.sub h1).sub h2).add h3).add h4).sub h5) using 1
  ring

lemma deriv_blowupStrictU_s₂ (s₂ u v₂ : ℂ) :
    deriv (fun t : ℂ => blowupStrictU t u v₂) s₂ =
      -4 * s₂ + 2 * u * s₂ + 36 * u ^ 4 * s₂ ^ 5 - 12 * u ^ 10 * s₂ ^ 11 :=
  (hasDerivAt_blowupStrictU_s₂ s₂ u v₂).deriv

lemma hasDerivAt_blowupStrictU_u (s₂ u v₂ : ℂ) :
    HasDerivAt (fun t : ℂ => blowupStrictU s₂ t v₂)
      (-1 + s₂ ^ 2 + 24 * u ^ 3 * s₂ ^ 6 - 10 * u ^ 9 * s₂ ^ 12) u := by
  unfold blowupStrictU
  have h0 : HasDerivAt (fun _ : ℂ => v₂ * (v₂ + 1)) 0 u := hasDerivAt_const u _
  have h1 : HasDerivAt (fun _ : ℂ => 2 * s₂ ^ 2) 0 u := hasDerivAt_const u _
  have h2 : HasDerivAt (fun t : ℂ => t) 1 u := hasDerivAt_id u
  have h3 : HasDerivAt (fun t : ℂ => t * s₂ ^ 2) (1 * s₂ ^ 2) u :=
    (hasDerivAt_id u).mul_const (s₂ ^ 2)
  have h4 : HasDerivAt (fun t : ℂ => 6 * t ^ 4 * s₂ ^ 6) (6 * (4 * u ^ 3) * s₂ ^ 6) u :=
    (((hasDerivAt_pow 4 u).const_mul (6 : ℂ)).mul_const (s₂ ^ 6))
  have h5 : HasDerivAt (fun t : ℂ => t ^ 10 * s₂ ^ 12) ((10 * u ^ 9) * s₂ ^ 12) u :=
    ((hasDerivAt_pow 10 u).mul_const (s₂ ^ 12))
  convert (((((h0.sub h1).sub h2).add h3).add h4).sub h5) using 1
  ring

lemma deriv_blowupStrictU_u (s₂ u v₂ : ℂ) :
    deriv (fun t : ℂ => blowupStrictU s₂ t v₂) u =
      -1 + s₂ ^ 2 + 24 * u ^ 3 * s₂ ^ 6 - 10 * u ^ 9 * s₂ ^ 12 :=
  (hasDerivAt_blowupStrictU_u s₂ u v₂).deriv

lemma hasDerivAt_blowupStrictV_u₃ (s₃ u₃ v : ℂ) :
    HasDerivAt (fun t : ℂ => blowupStrictV s₃ t v) (1 - 3 * v * u₃ ^ 2 + v * s₃ ^ 2) u₃ := by
  unfold blowupStrictV
  have h0 : HasDerivAt (fun _ : ℂ => (1 : ℂ)) 0 u₃ := hasDerivAt_const u₃ _
  have h1 : HasDerivAt (fun t : ℂ => t) 1 u₃ := hasDerivAt_id u₃
  have h2 : HasDerivAt (fun _ : ℂ => 2 * s₃ ^ 2) 0 u₃ := hasDerivAt_const u₃ _
  have h3 : HasDerivAt (fun t : ℂ => v * t ^ 3) (v * (3 * u₃ ^ 2)) u₃ :=
    (hasDerivAt_pow 3 u₃).const_mul v
  have h4 : HasDerivAt (fun t : ℂ => v * s₃ ^ 2 * t) (v * s₃ ^ 2 * 1) u₃ :=
    (hasDerivAt_id u₃).const_mul (v * s₃ ^ 2)
  have h5 : HasDerivAt (fun _ : ℂ => 6 * v ^ 4 * s₃ ^ 6) 0 u₃ := hasDerivAt_const u₃ _
  have h6 : HasDerivAt (fun _ : ℂ => v ^ 10 * s₃ ^ 12) 0 u₃ := hasDerivAt_const u₃ _
  convert ((((((h0.add h1).sub h2).sub h3).add h4).add h5).sub h6) using 1
  ring

lemma deriv_blowupStrictV_u₃ (s₃ u₃ v : ℂ) :
    deriv (fun t : ℂ => blowupStrictV s₃ t v) u₃ = 1 - 3 * v * u₃ ^ 2 + v * s₃ ^ 2 :=
  (hasDerivAt_blowupStrictV_u₃ s₃ u₃ v).deriv

lemma hasDerivAt_blowupStrictV_v (s₃ u₃ v : ℂ) :
    HasDerivAt (fun t : ℂ => blowupStrictV s₃ u₃ t)
      (-u₃ ^ 3 + s₃ ^ 2 * u₃ + 24 * v ^ 3 * s₃ ^ 6 - 10 * v ^ 9 * s₃ ^ 12) v := by
  unfold blowupStrictV
  have h0 : HasDerivAt (fun _ : ℂ => (1 : ℂ)) 0 v := hasDerivAt_const v _
  have h1 : HasDerivAt (fun _ : ℂ => u₃) 0 v := hasDerivAt_const v _
  have h2 : HasDerivAt (fun _ : ℂ => 2 * s₃ ^ 2) 0 v := hasDerivAt_const v _
  have h3 : HasDerivAt (fun t : ℂ => t * u₃ ^ 3) (1 * u₃ ^ 3) v :=
    (hasDerivAt_id v).mul_const (u₃ ^ 3)
  have h4 : HasDerivAt (fun t : ℂ => t * s₃ ^ 2 * u₃) (1 * s₃ ^ 2 * u₃) v :=
    ((hasDerivAt_id v).mul_const (s₃ ^ 2)).mul_const u₃
  have h5 : HasDerivAt (fun t : ℂ => 6 * t ^ 4 * s₃ ^ 6) (6 * (4 * v ^ 3) * s₃ ^ 6) v :=
    (((hasDerivAt_pow 4 v).const_mul (6 : ℂ)).mul_const (s₃ ^ 6))
  have h6 : HasDerivAt (fun t : ℂ => t ^ 10 * s₃ ^ 12) ((10 * v ^ 9) * s₃ ^ 12) v :=
    ((hasDerivAt_pow 10 v).mul_const (s₃ ^ 12))
  convert ((((((h0.add h1).sub h2).sub h3).add h4).add h5).sub h6) using 1
  ring

lemma deriv_blowupStrictV_v (s₃ u₃ v : ℂ) :
    deriv (fun t : ℂ => blowupStrictV s₃ u₃ t) v =
      -u₃ ^ 3 + s₃ ^ 2 * u₃ + 24 * v ^ 3 * s₃ ^ 6 - 10 * v ^ 9 * s₃ ^ 12 :=
  (hasDerivAt_blowupStrictV_v s₃ u₃ v).deriv

/-! ## 4. Smoothness Along the Blown-Up Central Fiber `X_0 = C_0 + C_1` -/

lemma smooth_sChart_exceptional (u₁ v₁ : ℂ) (h : blowupStrictS 0 u₁ v₁ = 0) :
    deriv (fun t => blowupStrictS 0 t v₁) u₁ ≠ 0 ∨
      deriv (fun t => blowupStrictS 0 u₁ t) v₁ ≠ 0 := by
  rw [deriv_blowupStrictS_u₁, deriv_blowupStrictS_v₁]
  by_contra hne
  push Not at hne
  rcases hne with ⟨hv₁, _⟩
  rw [hv₁] at h
  unfold blowupStrictS at h
  norm_num at h

lemma smooth_uChart_centralFiber (s₂ u v₂ : ℂ) (hfib : u = 0 ∨ s₂ = 0)
    (_ : blowupStrictU s₂ u v₂ = 0) :
    deriv (fun t => blowupStrictU t u v₂) s₂ ≠ 0 ∨
      deriv (fun t => blowupStrictU s₂ t v₂) u ≠ 0 ∨
      deriv (fun t => blowupStrictU s₂ u t) v₂ ≠ 0 := by
  rcases hfib with rfl | rfl
  · by_cases hs₂ : s₂ = 0
    · subst hs₂
      right; left
      rw [deriv_blowupStrictU_u]
      norm_num
    · left
      rw [deriv_blowupStrictU_s₂]
      have hval :
          -4 * s₂ + 2 * (0 : ℂ) * s₂ + 36 * (0 : ℂ) ^ 4 * s₂ ^ 5 -
            12 * (0 : ℂ) ^ 10 * s₂ ^ 11 = -4 * s₂ := by ring
      rw [hval]
      exact mul_ne_zero (by norm_num) hs₂
  · right; left
    rw [deriv_blowupStrictU_u]
    norm_num

lemma transverse_intersections_uChart (v₂ : ℂ) :
    (blowupStrictU 0 0 v₂ = 0 ↔ (v₂ = 0 ∨ v₂ = -1)) ∧
      deriv (fun t => blowupStrictU 0 t 0) 0 = -1 ∧
      deriv (fun t => blowupStrictU 0 t (-1)) 0 = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold blowupStrictU
    have hsimp :
        v₂ * (v₂ + 1) - 2 * (0 : ℂ) ^ 2 - 0 + 0 * (0 : ℂ) ^ 2 +
          6 * (0 : ℂ) ^ 4 * (0 : ℂ) ^ 6 - (0 : ℂ) ^ 10 * (0 : ℂ) ^ 12 = v₂ * (v₂ + 1) := by ring
    rw [hsimp, mul_eq_zero]
    constructor <;> intro h
    · rcases h with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (eq_neg_of_add_eq_zero_left h1)
    · rcases h with rfl | rfl <;> simp
  · rw [deriv_blowupStrictU_u]; norm_num
  · rw [deriv_blowupStrictU_u]; norm_num

lemma smooth_vChart_centralFiber (s₃ u₃ v : ℂ) (hfib : v = 0 ∨ s₃ = 0)
    (_ : blowupStrictV s₃ u₃ v = 0) :
    deriv (fun t => blowupStrictV t u₃ v) s₃ ≠ 0 ∨
      deriv (fun t => blowupStrictV s₃ t v) u₃ ≠ 0 ∨
      deriv (fun t => blowupStrictV s₃ u₃ t) v ≠ 0 := by
  rcases hfib with rfl | rfl
  · right; left
    rw [deriv_blowupStrictV_u₃]
    norm_num
  · by_cases hu₃ : u₃ = 0
    · subst hu₃
      right; left
      rw [deriv_blowupStrictV_u₃]
      norm_num
    · right; right
      rw [deriv_blowupStrictV_v]
      have hval :
          -u₃ ^ 3 + (0 : ℂ) ^ 2 * u₃ + 24 * v ^ 3 * (0 : ℂ) ^ 6 -
            10 * v ^ 9 * (0 : ℂ) ^ 12 = -(u₃ ^ 3) := by ring
      rw [hval]
      exact neg_ne_zero.mpr (pow_ne_zero 3 hu₃)

/-! ## 5. Main Theorem (`AppCA1BlowupI2StepProp`) -/

theorem appCA1BlowupI2Step_proof : AppCA1BlowupI2StepProp := by
  refine ⟨centralFiber_eq_nodalCubic,
    appCAffineEquation_tangentCone_decomp,
    a1_hessian_det,
    strictTransform_sChart,
    strictTransform_uChart,
    strictTransform_vChart,
    smooth_sChart_exceptional,
    smooth_uChart_centralFiber,
    transverse_intersections_uChart,
    smooth_vChart_centralFiber⟩

end ArchimedeanHeightPairing.NonHolder.AppendixC.BlowupI2
