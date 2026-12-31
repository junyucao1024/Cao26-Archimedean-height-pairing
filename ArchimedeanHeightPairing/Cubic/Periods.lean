module

public import ArchimedeanHeightPairing.Cubic.Relative
public import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
import Mathlib.Tactic

/-!
# The period map in the two invariant coordinates
-/

public section
noncomputable section

open Set Filter Metric TauCeti WeierstrassCurve
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Cubic

variable {n k : ℕ} {s q t z w u v d : ℂ}


open UpperHalfPlane EisensteinSeries ModularForm
open Tate

@[expose] def four := A ∘ nome
@[expose] def six := B ∘ nome

theorem four_apply (τ : ℍ) : four τ = E₄ τ := by
  rw [four,Function.comp_apply,A_eq,nome_eq,TauCeti.ModularForm.E₄_apply_eq_divisorSumAt]

theorem six_apply (τ : ℍ) : six τ = -E₆ τ := by
  rw [six,Function.comp_apply,B_eq,nome_eq,TauCeti.ModularForm.E₆_apply_eq_divisorSumAt]
  ring

theorem four_analytic (hz : 0 < z.im) : AnalyticAt ℂ four z :=
  (A_analytic ((nome_upper z).mpr hz)).comp (nome_analytic z)

theorem six_analytic (hz : 0 < z.im) : AnalyticAt ℂ six z :=
  (B_analytic ((nome_upper z).mpr hz)).comp (nome_analytic z)

theorem four_germ (hz : 0 < z.im) : four =ᶠ[𝓝 z] (E₄ ∘ ofComplex) := by
  filter_upwards [eventuallyEq_coe_comp_ofComplex hz] with w hw
  exact (congrArg four hw.symm).trans (four_apply _)

theorem six_germ (hz : 0 < z.im) : -six =ᶠ[𝓝 z] (E₆ ∘ ofComplex) := by
  filter_upwards [eventuallyEq_coe_comp_ofComplex hz] with w hw
  exact (congrArg (-six) hw.symm).trans
    ((congrArg Neg.neg (six_apply (ofComplex w))).trans (neg_neg _))

@[expose] def period : ℂ := 2 * Real.pi * Complex.I

theorem period_ne : period ≠ 0 := Complex.two_pi_I_ne_zero

theorem four_deriv (τ : ℍ) :
    deriv four τ = period * (E2 τ * four τ + six τ) / 3 := by
  have h := congrFun Derivative.normalizedDerivOfComplex_E₄ τ
  change period⁻¹ * deriv (E₄ ∘ ofComplex) (τ:ℂ) =
    (3:ℂ)⁻¹ * (E2 τ * E₄ τ - E₆ τ) at h
  rw [(four_germ τ.im_pos).deriv_eq,four_apply,six_apply]
  have hn := period_ne
  field_simp at h
  linear_combination h / 3

theorem six_deriv (τ : ℍ) :
    deriv six τ = period * (E2 τ * six τ + four τ ^ 2) / 2 := by
  have h := congrFun Derivative.normalizedDerivOfComplex_E₆ τ
  change period⁻¹ * deriv (E₆ ∘ ofComplex) (τ:ℂ) =
    (2:ℂ)⁻¹ * (E2 τ * E₆ τ - E₄ τ ^ 2) at h
  rw [← (six_germ τ.im_pos).deriv_eq,deriv.neg] at h
  rw [four_apply,six_apply]
  have hn := period_ne
  field_simp at h
  linear_combination -h / 2

/-- The determinant stays nonzero at both elliptic points. -/
theorem determinant (hz : 0 < z.im) :
    6 * six z * deriv four z - 4 * four z * deriv six z ≠ 0 := by
  let τ : ℍ := ⟨z,hz⟩
  have h := (isElliptic_complexTateCurve (nome_ne z) ((nome_upper z).mpr hz)).isUnit.ne_zero
  have he : four z ^ 3 - six z ^ 2 = 1728 * (complexTateCurve (nome z)).Δ :=
    (complexTateCurve (nome z)).c_relation.symm
  have h' : 6 * six z * deriv four z - 4 * four z * deriv six z =
      -(2 * period) * (four z ^ 3 - six z ^ 2) := by
    change 6 * six τ * deriv four τ - 4 * four τ * deriv six τ =
      -(2 * period) * (four τ ^ 3 - six τ ^ 2)
    rw [four_deriv,six_deriv]
    ring
  rw [h',he]
  exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero period_ne))
    (mul_ne_zero (by norm_num) h)

theorem initial (W : WeierstrassCurve ℂ) [W.IsElliptic] :
    ∃ τ d : ℂ, 0 < τ.im ∧ Match W (nome τ) d := by
  obtain ⟨τ,C,hC⟩ := W.exists_variableChange_smul_weierstrassCurve_periodPair_eq
  have he : complexTateVariableChange • τ.periodPair.weierstrassCurve = complexTateCurve (nome τ) :=
    _root_.UpperHalfPlane.complexTateVariableChange_smul_weierstrassCurve τ (nome_eq _)
  let c := complexTateVariableChange * C⁻¹
  have hw : c • W = complexTateCurve (nome τ) := by
    rw [← hC,← he]
    exact (mul_smul _ _ _).trans (congrArg _ (inv_smul_smul _ _))
  refine ⟨τ,c.u,τ.im_pos,c.u.ne_zero,?_,?_⟩
  · rw [A,← hw,variableChange_c₄,Units.val_inv_eq_inv_val,← mul_assoc,← mul_pow,
      mul_inv_cancel₀ c.u.ne_zero,one_pow,one_mul]
  rw [B,← hw,variableChange_c₆,Units.val_inv_eq_inv_val,← mul_assoc,← mul_pow,
    mul_inv_cancel₀ c.u.ne_zero,one_pow,one_mul]

end ArchimedeanHeightPairing.Cubic
