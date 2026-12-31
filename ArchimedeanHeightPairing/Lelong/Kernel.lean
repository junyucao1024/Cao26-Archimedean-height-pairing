module

public import ArchimedeanHeightPairing.Lelong.Parts
import Mathlib.Tactic

/-!
# A smooth regularization of log |z|² and its curvature
-/

public section
noncomputable section

open Filter Set Metric MeasureTheory ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ContDiff

namespace ArchimedeanHeightPairing.Lelong

variable {f g : ℂ → ℝ} {z : ℂ} {a r : ℝ}

@[expose] def square (a : ℝ) (z : ℂ) := ‖z‖ ^ 2 + a
@[expose] def regular (a : ℝ) (z : ℂ) := Real.log (square a z)
@[expose] def kernel (a : ℝ) (z : ℂ) := a / (Real.pi * (‖z‖ ^ 2 + a) ^ 2)

theorem positive (ha : 0 < a) (z : ℂ) : 0 < square a z := by unfold square; positivity
theorem smooth_square (a : ℝ) : ContDiff ℝ ∞ (square a) :=
  (contDiff_norm_sq ℝ).add contDiff_const

theorem smooth_regular (ha : 0 < a) : ContDiff ℝ ∞ (regular a) :=
  (smooth_square a).log (fun _ => (positive ha _).ne')

theorem deriv_square (a : ℝ) (z v : ℂ) :
    dir v (square a) z = 2 * inner ℝ z v := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) z).norm_sq.add_const a
  rw [dir, show fderiv ℝ (square a) z = _ from h.fderiv]
  simp [innerSL_apply_apply, two_mul]
  ring

theorem re_dir (a : ℝ) : dir 1 (square a) = fun z => 2 * z.re := by
  ext z
  simp [deriv_square, real_inner_eq_re_inner ℂ, RCLike.inner_apply]

theorem im_dir (a : ℝ) : dir Complex.I (square a) = fun z => 2 * z.im := by
  ext z
  simp [deriv_square, real_inner_eq_re_inner ℂ, RCLike.inner_apply]

theorem levi_square (a : ℝ) (z : ℂ) : levi (square a) z 1 = 4 := by
  rw [levi, smul_eq_mul, mul_one, ← twice (smooth_square a), ← twice (smooth_square a),
    re_dir, im_dir, dir, dir]
  have h₁ := ((Complex.reCLM.hasFDerivAt (x := z)).const_mul (2 : ℝ)).fderiv
  have h₂ := ((Complex.imCLM.hasFDerivAt (x := z)).const_mul (2 : ℝ)).fderiv
  erw [h₁, h₂]
  norm_num

theorem energy_square (a : ℝ) (z : ℂ) : energy (square a) z 1 = 4 * ‖z‖ ^ 2 := by
  change (dir 1 (square a) z)^2 + (dir (Complex.I • (1 : ℂ)) (square a) z)^2 = _
  rw [smul_eq_mul, mul_one, re_dir, im_dir, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

theorem dd_regular (ha : 0 < a) (z : ℂ) : dd (regular a) z = -kernel a z := by
  have hh := levi_scalar (Real.contDiffAt_log.mpr (positive ha z).ne')
    ((smooth_square a).of_le (m := 2) (by simp)).contDiffAt 1
  rw [Real.deriv_log', show deriv (Inv.inv : ℝ → ℝ) (square a z) =
    -((square a z)^2)⁻¹ from deriv_inv, levi_square, energy_square] at hh
  change -(levi (Real.log ∘ square a) z 1) / (4 * Real.pi) = _
  rw [hh, kernel]
  have h := positive ha z
  unfold square at *
  field_simp
  ring

end ArchimedeanHeightPairing.Lelong
