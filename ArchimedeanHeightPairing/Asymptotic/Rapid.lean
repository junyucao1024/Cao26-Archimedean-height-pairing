module

public import ArchimedeanHeightPairing.Bridge.Logarithm
import Mathlib.Tactic

/-!
# Errors in the logarithmic expansion

On a punctured disc a positive power of the radius absorbs every fixed
power of the logarithm. We record the latter property in a form stable
under the finite sums and products with logarithms used below.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

def Rapid (f : ℂ → ℝ) : Prop :=
  ∀ k : ℕ, Tendsto (fun s => logLength s ^ k * f s) (𝓝[≠] (0 : ℂ)) (𝓝 0)

namespace Rapid

variable {f g : ℂ → ℝ}

theorem zero : Rapid (fun _ => 0) := fun _ => by simp

theorem tendsto (h : Rapid f) : Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  simpa using h 0

theorem congr (h : Rapid f) (e : f =ᶠ[𝓝[≠] (0 : ℂ)] g) : Rapid g :=
  fun k => (h k).congr' (e.mono fun s he => congrArg (logLength s ^ k * ·) he)

theorem mono (hg : Rapid g) (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), |f s| ≤ g s) : Rapid f := by
  intro k
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ (hg k)
  filter_upwards [h, tendsto_logLength.eventually (eventually_gt_atTop 0)] with s hs hL
  rw [abs_mul, abs_of_nonneg (pow_nonneg hL.le k)]
  exact mul_le_mul_of_nonneg_left hs (pow_nonneg hL.le _)

theorem add (hf : Rapid f) (hg : Rapid g) : Rapid (fun s => f s + g s) := fun k => by
  simp_rw [mul_add]
  simpa only [add_zero] using (hf k).add (hg k)

theorem sub (hf : Rapid f) (hg : Rapid g) : Rapid (fun s => f s - g s) := fun k => by
  simp_rw [mul_sub]
  simpa only [sub_zero] using (hf k).sub (hg k)

theorem mul (hf : Rapid f) (c : ℝ) : Rapid (fun s => f s * c) := fun k => by
  simp_rw [← mul_assoc]
  simpa only [zero_mul] using (hf k).mul_const c

theorem const_mul (hf : Rapid f) (c : ℝ) : Rapid (fun s => c * f s) :=
  (hf.mul c).congr <| Eventually.of_forall fun _ => mul_comm _ _

theorem length (hf : Rapid f) : Rapid (fun s => logLength s * f s) := fun k => by
  simpa only [pow_succ, mul_assoc] using hf (k + 1)

theorem log (hf : Rapid f) : Rapid (fun s => ell s * f s) := by
  simpa only [ell_length, mul_assoc] using hf.length.const_mul (-2)

theorem sum {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℝ) (h : ∀ i ∈ S, Rapid (f i)) :
    Rapid (fun s => ∑ i ∈ S, f i s) := by
  intro k
  simp_rw [Finset.mul_sum]
  simpa only [Finset.sum_const_zero] using
    (tendsto_finsetSum S fun i hi => h i hi k)

end Rapid

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {π : Y → ℂ}

namespace Cross

variable (c : Cross B π)

@[expose] def scale (s : ℂ) :=
  Real.exp (-(c.m + c.n : ℝ)⁻¹ * Real.log ‖c.a‖) *
    Real.exp (-(c.m + c.n : ℝ)⁻¹ * logLength s)

theorem scale_pos (s : ℂ) : 0 < c.scale s := by unfold scale; positivity

theorem scale_rapid : Rapid c.scale := by
  refine Rapid.const_mul (f := fun s => Real.exp (-(c.m + c.n : ℝ)⁻¹ * logLength s)) ?_ _
  intro k
  have hm := c.pos
  simpa only [Function.comp_def, Real.rpow_natCast] using
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k (c.m + c.n : ℝ)⁻¹
      (by positivity)).comp tendsto_logLength

theorem scale_pow {s : ℂ} (hs : s ≠ 0) :
    c.scale s ^ (c.m + c.n) = ‖s / c.a‖ := by
  have hm := c.pos
  have h : (c.m + c.n : ℝ) ≠ 0 := by positivity
  rw [scale, ← Real.exp_add, ← Real.exp_natCast_mul, Nat.cast_add, logLength,
    show (c.m + c.n : ℝ) * (_ + _) = Real.log ‖s‖ - Real.log ‖c.a‖ from
      show (c.m + c.n : ℝ) * (-(c.m + c.n : ℝ)⁻¹ * Real.log ‖c.a‖ +
        -(c.m + c.n : ℝ)⁻¹ * -Real.log ‖s‖) = _ by field_simp; ring,
    Real.exp_sub, Real.exp_log (norm_pos_iff.mpr hs), Real.exp_log (norm_pos_iff.mpr c.unit),
    norm_div]

end Cross
end ArchimedeanHeightPairing
