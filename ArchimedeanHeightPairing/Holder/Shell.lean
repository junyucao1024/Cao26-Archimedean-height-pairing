module

public import ArchimedeanHeightPairing.Holder.Roots
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

/-!
# The moving annulus in the sector comparison
-/

public section
noncomputable section

open Filter Set Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry
open scoped Topology ContDiff

namespace ArchimedeanHeightPairing

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {π : Y → ℂ}

namespace Cross

variable (c : Cross B π) {s t b b' y : ℂ} {d j : Bool} {r ρ : ℝ}

@[expose] def shell (s t : ℂ) :=
  closedBall (0 : ℂ) (max (c.scale s) (c.scale t)) \ ball 0 (min (c.scale s) (c.scale t))

theorem shell_measurable (s t : ℂ) : MeasurableSet (c.shell s t) :=
  measurableSet_closedBall.diff measurableSet_ball

theorem shell_finite (s t : ℂ) : volume (c.shell s t) ≠ ⊤ :=
  (lt_of_le_of_lt (measure_mono sdiff_subset) measure_closedBall_lt_top).ne

theorem shell_volume (hs : c.scale s ≤ 1) (ht : c.scale t ≤ 1)
    (hd : |c.scale s - c.scale t| ≤ ρ ^ 2) :
    volume.real (c.shell s t) ≤ ρ ^ 2 * 2 * Real.pi := by
  let R := max (c.scale s) (c.scale t)
  let u := min (c.scale s) (c.scale t)
  have hu : 0 ≤ u := le_min (c.scale_pos _).le (c.scale_pos _).le
  have hu' : u ≤ R := min_le_max
  have hR := hu.trans hu'
  rw [shell, measureReal_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall hu'))
    measurableSet_ball measure_closedBall_lt_top.ne, measureReal_def, measureReal_def, Complex.volume_closedBall,
    Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hR, ENNReal.toReal_ofReal hu,
    ENNReal.coe_toReal, ← sub_mul, sq_sub_sq]
  have hd' : R - u ≤ ρ ^ 2 := by rwa [show R - u = _ from max_sub_min_eq_abs _ _, abs_sub_comm]
  have hR' : R ≤ 1 := max_le hs ht
  apply mul_le_mul_of_nonneg_right _ Real.pi_pos.le
  rw [mul_comm (R + u)]
  exact mul_le_mul hd' (by linarith : R + u ≤ 2) (add_nonneg hR hu) (sq_nonneg _)

theorem shell_of_missing (hy : y ∈ c.domain r j s d) (ht : y ∉ c.domain r j t d) :
    y ∈ c.shell s t := by
  have hh := outer_le (hy.2.resolve_left (fun hn => ht ⟨hy.1, Or.inl hn⟩))
  exact ⟨mem_closedBall_zero_iff.mpr ((c.missing hy.1 ht).trans (le_max_right _ _)),
    fun h => not_lt_of_ge ((min_le_left _ _).trans hh) (mem_ball_zero_iff.mp h)⟩

theorem shell_comm (s t : ℂ) : c.shell s t = c.shell t s := by rw [shell, shell, min_comm, max_comm]

theorem LogWeight.small {g : ℂ → ℝ} (hg : LogWeight g)
    (hp : 0 < ρ) (he : ρ ≤ ‖y‖) (hy : ‖y‖ ≤ 1) : |g y| ≤ 4 / ρ := by
  have h := hp.trans_le he
  refine (hg.estimate _ (norm_pos_iff.mp h) hy).trans ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_ge h hy
    (by norm_num : (-1 : ℝ) ≤ -(1 / 2))).trans (by
      rw [Real.rpow_neg_one]; exact inv_anti₀ hp he
    )) (by norm_num)

@[expose] def errorBound (s t : ℂ) (C ρ : ℝ) (y : ℂ) :=
  C * ρ * majorant y + (c.shell s t).indicator (fun _ => C * (4 / ρ)) y

theorem error_integrable (s t : ℂ) (C ρ r : ℝ) :
    IntegrableOn (c.errorBound s t C ρ) (ball 0 r) :=
  ((majorant_integrable r).const_mul _).add <|
    (integrableOn_const measure_ball_lt_top.ne).integrable.indicator (c.shell_measurable s t)

theorem error_integral (hs : c.scale s ≤ 1) (ht : c.scale t ≤ 1)
    (hd : |c.scale s - c.scale t| ≤ ρ ^ 2) (hp : 0 < ρ) {C : ℝ} (hc : 0 ≤ C) (r : ℝ) :
    (∫ y in ball 0 r, c.errorBound s t C ρ y) ≤
      C * ((∫ y in ball (0 : ℂ) r, majorant y) + 8 * Real.pi) * ρ := by
  unfold errorBound
  rw [integral_add ((majorant_integrable r).const_mul (C * ρ))
    ((integrableOn_const measure_ball_lt_top.ne).integrable.indicator (c.shell_measurable s t)), integral_const_mul,
    integral_indicator_const _ (c.shell_measurable s t), smul_eq_mul,
    measureReal_restrict_apply (c.shell_measurable s t)]
  have h := (measureReal_mono (μ := volume) (inter_subset_left (s := c.shell s t)
    (t := ball 0 r)) (c.shell_finite _ _)).trans (c.shell_volume hs ht hd)
  calc
    _ ≤ C * ρ * (∫ y in ball (0 : ℂ) r, majorant y) +
        ρ ^ 2 * 2 * Real.pi * (C * (4 / ρ)) := by gcongr
    _ = _ := by field_simp; ring

end Cross
end ArchimedeanHeightPairing
