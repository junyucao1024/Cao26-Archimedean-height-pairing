module

public import ArchimedeanHeightPairing.Lelong.Log
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

/-!
# A smooth logarithm with positive averaging kernel

Outside x = a the primitive is log x. Inside, replace the denominator
of its derivative by x + δ(x), with δ nonnegative and nonincreasing.
The radial Laplacian then has the sign of δ − x δ′.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Classical

namespace ArchimedeanHeightPairing.Regular

open MeasureTheory Real ArchimedeanHeightPairing.LocalGeometry.TestFunction ArchimedeanHeightPairing.Lelong

namespace Profile

variable {a x : ℝ}

@[expose] def bump (a x : ℝ) := (a - x) * smoothTransition (1 - x / a)
@[expose] def denom (a x : ℝ) := x + bump a x

theorem smooth_bump (a : ℝ) : ContDiff ℝ ∞ (bump a) :=
  (contDiff_const.sub contDiff_id).mul (smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_id.div_const a)))

theorem smooth_denom (a : ℝ) : ContDiff ℝ ∞ (denom a) :=
  contDiff_id.add (smooth_bump a)

theorem vanish (ha : 0 < a) (hx : a ≤ x) : bump a x = 0 := by
  rw [bump,smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((one_le_div ha).mpr hx)),mul_zero]

theorem nonneg (ha : 0 < a) (x : ℝ) : 0 ≤ bump a x := by
  rcases le_total a x with h|h
  · exact (vanish ha h).ge
  exact mul_nonneg (sub_nonneg.mpr h) (smoothTransition.nonneg _)

theorem antitone (ha : 0 < a) : Antitone (bump a) := by
  intro x y h
  rcases le_total a y with hy|hy
  · rw [vanish ha hy]
    exact nonneg ha x
  exact mul_le_mul (sub_le_sub_left h _) (smoothTransition.monotone
    (sub_le_sub_left (div_le_div_of_nonneg_right h ha.le) _))
    (smoothTransition.nonneg _) (sub_nonneg.mpr (h.trans hy))

theorem positive (ha : 0 < a) (x : ℝ) : 0 < denom a x := by
  rcases lt_or_ge 0 x with hx|hx
  · exact add_pos_of_pos_of_nonneg hx (nonneg ha x)
  rw [denom,bump,smoothTransition.one_of_one_le
    (by linarith [div_nonpos_of_nonpos_of_nonneg hx ha.le])]
  linarith

@[expose] def primitive (a x : ℝ) :=
  log a + ∫ y in a..x, (denom a y)⁻¹

theorem rate (ha : 0 < a) (x : ℝ) :
    HasDerivAt (primitive a) (denom a x)⁻¹ x := by
  have h := (smooth_denom a).continuous.inv₀ fun y => (positive ha y).ne'
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable a x)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).const_add (log a)

theorem derivative (ha : 0 < a) :
    deriv (primitive a) = fun x => (denom a x)⁻¹ := funext fun x => (rate ha x).deriv

theorem smooth (ha : 0 < a) : ContDiff ℝ ∞ (primitive a) := by
  rw [contDiff_infty_iff_deriv,derivative ha]
  exact ⟨fun x => (rate ha x).differentiableAt,(smooth_denom a).inv (fun y => (positive ha y).ne')⟩

theorem outside (ha : 0 < a) (hx : a ≤ x) : primitive a x = log x := by
  have he : (∫ y in a..x, (denom a y)⁻¹) = ∫ y in a..x, y⁻¹ := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hx] at hy
    simp [denom,vanish ha hy.1]
  rw [primitive,he,integral_inv_of_pos ha (ha.trans_le hx),
    Real.log_div (ha.trans_le hx).ne' ha.ne']
  ring

theorem acceleration (ha : 0 < a) (x : ℝ) :
    deriv (deriv (primitive a)) x = -(1 + deriv (bump a) x) / (denom a x)^2 := by
  rw [derivative ha]
  have h := (smooth_bump a).differentiable (by simp) x
  exact (((hasDerivAt_id' x).add h.hasDerivAt).inv (positive ha x).ne').deriv

end Profile

end ArchimedeanHeightPairing.Regular
