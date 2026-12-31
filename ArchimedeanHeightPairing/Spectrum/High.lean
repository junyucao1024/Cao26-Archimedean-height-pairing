module

public import ArchimedeanHeightPairing.Spectrum.Projection
public import ArchimedeanHeightPairing.FibreAnalysis.Heat.Distribution
public import ArchimedeanHeightPairing.FibreAnalysis.Green.Removal
public import ArchimedeanHeightPairing.FibreAnalysis.Green.Shift
import Mathlib.Tactic

/-!
# The truncated Green kernel and the high-frequency potential

The high kernel has zero integral. Its lower bound comes from splitting
the heat integral at time one. Adding the opposite constant to the kernel
therefore gives a nonnegative row with a prescribed mass.
-/

public section
noncomputable section

open Set Filter MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Line M]
    [IsManifold 𝓘(ℂ, Line) ω M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
    {g : KahlerForm 1 M} {a b u v : M → ℝ} {N i : ℕ} {B : Eigenbasis g}

open Heat

variable [ConnectedSpace M] {S U γ L α A R : ℝ} {x : M} {f : M → ℝ}

private theorem low_zero (B : Eigenbasis g) (N : ℕ) (x : M) :
    (∫ y, low B N x y ∂g.volume) = 0 := by
  have he := low_test B N (f := fun _ => (1 : ℝ)) contMDiff_const x
  simp only [mul_one] at he
  rw [he]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hd := (B.isEigenfunction i).mean_zero (B.value_pos (Finset.mem_Ico.mp hi).1).ne'
  simp [pair, hd]

theorem high_zero (h : Control B S) (hN : 0 < N)
    (hr : Poisson.Row g g.volume x f) (hc : ∀ y, x ≠ y → ContinuousAt f y) :
    (∫ y, high B N x y ∂g.volume) = 0 := by
  rw [integral_congr_ae (h.high_ae hr hc hN)]
  simp only [Pi.sub_apply]
  rw [integral_sub hr.finite
    (Poisson.integrable _ (low_continuous _ _ _)), hr.zero, low_zero, sub_zero]

theorem high_representation (h : Control B S) (hN : 0 < N)
    (hr : Poisson.Row g g.volume x f) (hc : ∀ y, x ≠ y → ContinuousAt f y)
    (hu : Preferred g a u) :
    tailPart B N u x = ∫ y, high B N x y * (2 * Real.pi * a y) ∂g.volume := by
  let b := (2 * Real.pi) • a
  have hb : Smooth 1 b := hu.1.datum.smul _
  rw [tailPart, Pi.sub_apply, hu.low_apply B hN, ← low_test B N hb,
    ← hr.represents hu.strong hb.continuous,
    ← integral_sub (Poisson.mul_integrable hr.finite hb.continuous)
      (Poisson.mul_integrable (Poisson.integrable g (low_continuous _ _ _)) hb.continuous)]
  apply integral_congr_ae
  filter_upwards [h.high_ae hr hc hN] with y hy
  simp only [hy, b, Pi.sub_apply, sub_mul, Pi.smul_apply, smul_eq_mul]

/-- The coefficient of the sup norm of the trace is independent of the datum. -/
theorem high_estimate (h : Control B S) (hN : 0 < N)
    (hg : 0 < γ) (hval : γ ≤ B.value N) (hb : Bounded B N U)
    (H : Poisson.Control g L α A) (hu : Preferred g a u) (ha : ∀ y, |a y| ≤ R) (x : M) :
    |tailPart B N u x| ≤
      (N * U ^ 2 + bound 1 S 1 / γ) * g.volume.real univ * (2 * Real.pi) * R := by
  obtain ⟨_, k, hk⟩ := Green.kernel H x
  have hc : ∀ y, x ≠ y → ContinuousAt k y := fun _ hy => hk.regular hy.symm
  let C : ℝ := N * U ^ 2 + bound 1 S 1 / γ
  let r (y : M) := max (-C) (high B N x y)
  have he : high B N x =ᵐ[g.volume] r := by
    have ha' : ∀ᵐ y ∂g.volume, y ≠ x := by
      rw [ae_iff]
      simpa only [not_not, ofPred_eq_eq_singleton] using Green.volume_singleton g one_pos x
    filter_upwards [ha'] with y hy
    exact (max_eq_right (h.high_lower hN hg hval hb hy.symm)).symm
  have hi : Integrable r g.volume := (h.high_finite hk.row hc hN).congr he
  have hz : (∫ y, r y ∂g.volume) = 0 := (integral_congr_ae he.symm).trans
    (high_zero h hN hk.row hc)
  have he' : tailPart B N u x = ∫ y, r y * (2 * Real.pi * a y) ∂g.volume := by
    rw [high_representation h hN hk.row hc hu]
    exact integral_congr_ae (he.mul (EventuallyEq.rfl))
  rw [he', mul_assoc _ (2 * Real.pi)]
  apply Green.shifted_abs (f := fun y => 2 * Real.pi * a y) hi hz (fun _ => le_max_left _ _) (continuous_const.mul
    hu.1.datum.continuous)
  · rw [integral_const_mul, hu.1.degree, mul_zero]
  · intro y
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact mul_le_mul_of_nonneg_left (ha y) (by positivity)

end ArchimedeanHeightPairing
