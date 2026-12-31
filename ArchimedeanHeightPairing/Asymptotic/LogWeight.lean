module

public import ArchimedeanHeightPairing.Asymptotic.Jet
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Tactic

/-!
# Integrable majorant for the transverse logarithm

The loss of one inverse radius in the slope estimate is harmless in
complex dimension one, even after insertion of log |y|².
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

namespace Cross

@[expose] def majorant (y : ℂ) : ℝ := 4 * ‖y‖ ^ (-(3 / 2) : ℝ)

theorem majorant_integrable (r : ℝ) : IntegrableOn majorant (ball (0 : ℂ) r) := by
  refine integrableOn_ball_of_norm_le_rpow (C := 4) (α := 3 / 2)
    (by norm_num [Complex.finrank_real_complex])
    (by norm_num [Complex.finrank_real_complex]) (Eventually.of_forall fun y => ?_) ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (by unfold majorant; positivity : 0 ≤ majorant _)]
    exact le_rfl
  · exact (show Measurable majorant by unfold majorant; fun_prop).aestronglyMeasurable

theorem ae_punctured {U : Set ℂ} : ∀ᵐ y ∂volume.restrict U, y ≠ (0 : ℂ) := by
  apply ae_restrict_of_ae
  simp [ae_iff]

theorem inv_ge_one {y : ℂ} (hy : y ≠ 0) (h : ‖y‖ ≤ 1) : 1 ≤ ‖y‖⁻¹ := by
  rw [← one_div, le_div_iff₀ (norm_pos_iff.mpr hy), one_mul]
  exact h

structure LogWeight (g : ℂ → ℝ) : Prop where
  measurable : Measurable g
  estimate : ∀ y, y ≠ 0 → ‖y‖ ≤ 1 → |g y| ≤ 4 * ‖y‖ ^ (-(1 / 2) : ℝ)

theorem plain : LogWeight (fun _ => 1) where
  measurable := measurable_const
  estimate y hy h := by
    rw [abs_one]
    linarith [Real.one_le_rpow_of_pos_of_le_one_of_nonpos
      (norm_pos_iff.mpr hy) h (show -(1 / 2 : ℝ) ≤ 0 by norm_num)]

theorem logarithm : LogWeight ell where
  measurable := (measurable_norm.pow_const (2 : ℕ)).log
  estimate y hy h := by
    have hp := norm_pos_iff.mpr hy
    have ht := Real.log_le_rpow_div (inv_nonneg.mpr hp.le) (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.log_inv, Real.inv_rpow hp.le] at ht
    rw [ell_eq, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (Real.log_nonpos hp.le h)), Real.rpow_neg hp.le]
    linarith

namespace LogWeight

variable {g : ℂ → ℝ} (hg : LogWeight g) {y : ℂ} {r : ℝ}
include hg

theorem bound (hy : y ≠ 0) (h : ‖y‖ ≤ 1) : ‖y‖⁻¹ * |g y| ≤ majorant y := by
  refine (mul_le_mul_of_nonneg_left (hg.estimate _ hy h) (inv_nonneg.mpr (norm_nonneg _))).trans ?_
  rw [majorant, show -(3 / 2 : ℝ) = -1 + -(1 / 2) by norm_num, Real.rpow_add
    (norm_pos_iff.mpr hy), Real.rpow_neg_one]
  exact le_of_eq (by ring)

theorem integrable (hr : r ≤ 1) : IntegrableOn g (ball (0 : ℂ) r) := by
  refine (majorant_integrable r).mono' hg.measurable.aestronglyMeasurable ?_
  filter_upwards [ae_punctured, ae_restrict_mem measurableSet_ball] with y hy hu
  have h := (mem_ball_zero_iff.mp hu).le.trans hr
  exact (le_mul_of_one_le_left (abs_nonneg _) (inv_ge_one hy h)).trans (hg.bound hy h)

end LogWeight
end Cross
end ArchimedeanHeightPairing
