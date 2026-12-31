module

public import ArchimedeanHeightPairing.Vertical.Energy
import Mathlib.Tactic

/-!
# The cost of a jump on an annulus

In one sector the transverse logarithm has squared gradient 4b²/|y|².
Polar integration on the half-open annulus gives an exact logarithmic
lower bound. The angular cut carries no multiplicity.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {π : Y → ℂ}

namespace Cross

variable (c : Cross B π) {s b y x : ℂ} {d : Bool}

@[expose] def band (a r : ℝ) := (fun y : ℂ => ‖y‖) ⁻¹' Ico a r

theorem band_measurable (a r : ℝ) : MeasurableSet (band a r) :=
  measurableSet_Ico.preimage measurable_norm

theorem band_integrable {a : ℝ} (ha : 0 < a) (r k : ℝ) :
    IntegrableOn (fun y => k / ‖y‖ ^ 2) (band a r) := by
  let U := closedBall (0 : ℂ) r ∩ {y : ℂ | a ≤ ‖y‖}
  have hc : IsCompact U := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have h : ContinuousOn (fun y : ℂ => k / ‖y‖ ^ 2) U :=
    continuousOn_const.div (continuous_norm.pow 2).continuousOn
      (fun _ hy => pow_ne_zero _ (ha.trans_le hy.2).ne')
  exact (h.integrableOn_compact hc).mono_set fun y hy =>
    ⟨mem_closedBall_zero_iff.mpr hy.2.le, hy.1⟩

theorem band_integral {a r : ℝ} (ha : 0 < a) (hr : a < r) (k : ℝ) :
    (∫ y in band a r, k / ‖y‖ ^ 2) =
      2 * (volume.real (ball (0 : ℂ) 1)) * k * Real.log (r / a) := by
  let f : ℝ → ℝ := (Ico a r).indicator (fun y => k / y ^ 2)
  have hf : (band a r).indicator (fun y => k / ‖y‖ ^ 2) = fun y : ℂ => f ‖y‖ := by
    ext y
    simp [band, f, indicator]
  have ht : (fun y => y ^ (Module.finrank ℝ ℂ - 1) • f y) =
      (Ico a r).indicator (fun y => k * y⁻¹) := by
    ext y
    by_cases h : y ∈ Ico a r
    · have hy := (ha.trans_le h.1).ne'
      simp only [f, indicator_of_mem h, Complex.finrank_real_complex, Nat.reduceSub,
        pow_one, smul_eq_mul]
      field_simp
    · simp [f, indicator_of_notMem h]
  have hi : Ico a r ⊆ Ioi 0 := fun y hy => ha.trans_le hy.1
  have he : (0 : ℝ) ∉ uIcc a r := by rw [uIcc_of_le hr.le]; exact fun h => ha.not_ge h.1
  rw [← integral_indicator (band_measurable a r), hf, integral_fun_norm_addHaar volume f, ht,
    integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
    inter_eq_self_of_subset_left hi, integral_Ico_eq_integral_Ioc, integral_const_mul,
    ← intervalIntegral.integral_of_le hr.le, integral_inv he, Complex.finrank_real_complex,
    nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

theorem band_domain {r : ℝ} (hn : c.n ≠ 0) (s : ℂ) (d : Bool) :
    c.domain r false s d = band (c.scale s) r ∩ base r d := by
  ext y
  simp only [domain, hn, false_or, outer, Bool.false_eq_true, ↓reduceIte, band, base,
    mem_inter_iff, mem_preimage, mem_Ico, mem_ball_zero_iff]
  tauto

theorem band_sum {r : ℝ} (hn : c.n ≠ 0) (he : c.scale s < r) (k : ℝ) :
    (∑ i ∈ c.labels, ∫ y in c.domain r false s i.1, k / ‖y‖ ^ 2) =
      (c.m : ℝ) * (2 * volume.real (ball (0 : ℂ) 1) * k * Real.log (r / c.scale s)) := by
  have hm := band_measurable (c.scale s) r
  have hi := (band_integrable (c.scale_pos s) r k).integrable_indicator hm
  have hs : band (c.scale s) r ⊆ ball (0 : ℂ) r := fun _ hy => mem_ball_zero_iff.mpr hy.2
  have h := c.axes_sum (r := r) hi.integrableOn
  simp_rw [integral_indicator hm, Measure.restrict_restrict hm,
    inter_eq_self_of_subset_left hs, band_integral (c.scale_pos s) he] at h
  simp_rw [c.band_domain hn]
  exact h

end Cross
end ArchimedeanHeightPairing
