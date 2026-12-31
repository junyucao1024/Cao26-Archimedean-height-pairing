module

public import ArchimedeanHeightPairing.Smooth.Profile
import Mathlib.Tactic

/-!
# Radial kernels for the local mean identity
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Classical

namespace ArchimedeanHeightPairing.Regular

open MeasureTheory ArchimedeanHeightPairing.Lelong ArchimedeanHeightPairing.LocalGeometry.TestFunction

namespace Profile

variable {r : ℝ} {z : ℂ}

@[expose] def radial (r : ℝ) := primitive (r^2) ∘ square 0
@[expose] def weight (r : ℝ) (z : ℂ) := radial r z - ell z
@[expose] def average (r : ℝ) (z : ℂ) := -dd (radial r) z

theorem smooth_radial (hr : 0 < r) : ContDiff ℝ ∞ (radial r) :=
  (smooth (sq_pos_of_pos hr)).comp (smooth_square 0)

theorem smooth_average (hr : 0 < r) : ContDiff ℝ ∞ (average r) :=
  (dd_smooth (smooth_radial hr)).neg

theorem curvature (hr : 0 < r) (z : ℂ) :
    average r z = (bump (r^2) (‖z‖^2) - ‖z‖^2 * deriv (bump (r^2)) (‖z‖^2)) /
      (Real.pi * (denom (r^2) (‖z‖^2))^2) := by
  have h := sq_pos_of_pos hr
  have he := levi_scalar ((smooth h).of_le (m := 2) (by simp)).contDiffAt
    ((smooth_square 0).of_le (m := 2) (by simp)).contDiffAt (x := z) 1
  rw [acceleration h,derivative h,energy_square,levi_square] at he
  rw [average,dd,minusDDC,radial,he,square,add_zero]
  have hp := Real.pi_pos
  have hd := positive h (‖z‖^2)
  field_simp
  unfold denom
  ring

theorem average_nonneg (hr : 0 < r) (z : ℂ) : 0 ≤ average r z := by
  rw [curvature hr]
  have h := sq_pos_of_pos hr
  exact div_nonneg (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos
    (sq_nonneg _) (antitone h).deriv_nonpos).trans (nonneg h _))) (by positivity)

theorem average_pos (hr : 0 < r) : 0 < average r 0 := by
  rw [curvature hr]
  have h := sq_pos_of_pos hr
  simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    zero_mul,sub_zero]
  have hp := positive h 0
  have hb : 0 < bump (r^2) 0 := by simpa [denom] using hp
  positivity

theorem radial_outside (hr : 0 < r) (h : r ≤ ‖z‖) :
    radial r z = ell z := by
  rw [radial, Function.comp_apply,square,add_zero,ell,outside (sq_pos_of_pos hr)
    (pow_le_pow_left₀ hr.le h _)]

theorem weight_zero (hr : 0 < r) (h : r ≤ ‖z‖) : weight r z = 0 :=
  sub_eq_zero.mpr (radial_outside hr h)

theorem average_zero (hr : 0 < r) (h : r < ‖z‖) : average r z = 0 := by
  have he : radial r =ᶠ[𝓝 z] ell := by
    filter_upwards [continuousAt_id.norm.eventually (lt_mem_nhds h)] with w hw
    exact radial_outside hr hw.le
  have hn : z ≠ 0 := norm_pos_iff.mp (hr.trans h)
  rw [average,dd,minusDDC_congr he]
  exact neg_eq_zero.mpr (minusDDC_ell (f := id) contDiffAt_id hn)

theorem weight_integrable (hr : 0 < r) (hb : r < 1) :
    IntegrableOn (weight r) (closedBall 0 r) := by
  have hh : IntegrableOn ell (closedBall 0 r) :=
    (Cross.logarithm.integrable (le_refl 1)).mono_set (closedBall_subset_ball hb)
  exact ((smooth_radial hr).continuous.continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)).sub hh

end Profile

end ArchimedeanHeightPairing.Regular
