module

public import ArchimedeanHeightPairing.Correlation.Cut
import Mathlib.Tactic

/-!
# The total variation of the reconstruction error

An extra weight, one minus the sum of the cutoffs, accounts for the
middle of each neck. We can estimate its contribution without dividing
by the pulled-back metric on any exceptional component.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {E X B Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace Y] [ChartedSpace B Y]
    {D : Degeneration E X 1} {t s : ℂ}

open ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry.Snc Resolution

namespace Correlation

variable {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [Fintype ι] {μ : Measure M} [IsFiniteMeasure μ]

theorem pointwise {a b : ι → ℝ} (hb : ∀ i, 0 ≤ b i) (hs : ∑ i, b i ≤ 1) (x : ℝ) :
    |x - ∑ i, a i * b i| ≤ |x| - (∑ i, b i * |x|) + ∑ i, b i * |x - a i| := by
  have he : x - ∑ i, a i * b i =
      (1 - ∑ i, b i) * x + ∑ i, b i * (x - a i) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm (b _) (a _)]
    ring
  rw [he, ← Finset.sum_mul, ← one_sub_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs)]
  apply add_le_add_right
  simpa only [abs_mul, abs_of_nonneg (hb _)] using
    (Finset.abs_sum_le_sum_abs (fun i => b i * (x - a i)) Finset.univ)

theorem aggregate {f : M → ℝ} (hf : Continuous f) (a : ι → ℝ) {b : ι → M → ℝ}
    (hc : ∀ i, Continuous (b i)) (hb : ∀ i x, 0 ≤ b i x) (hs : ∀ x, ∑ i, b i x ≤ 1) :
    (∫ x, |f x - combine b a x| ∂μ) ≤
      (∫ x, |f x| ∂μ) - (∑ i, ∫ x, b i x * |f x| ∂μ) +
        ∑ i, ∫ x, b i x * |f x - a i| ∂μ := by
  have h {p : M → ℝ} (hp : Continuous p) : Integrable p μ :=
    hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₀ := h hf.abs
  have h₁ (i : ι) (_ : i ∈ Finset.univ) : Integrable (fun x => b i x * |f x|) μ := h ((hc i).mul hf.abs)
  have h₂ (i : ι) (_ : i ∈ Finset.univ) :
      Integrable (fun x => b i x * |f x - a i|) μ :=
    h ((hc i).mul (hf.sub (continuous_const (y := a i))).abs)
  have h₃ : Continuous (combine b a) := by
    simp_rw [show combine b a = fun x => ∑ i, a i * b i x from funext (combine_apply _ _)]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (hc i)
  have hi := integrable_finsetSum _ h₁
  have hj := integrable_finsetSum _ h₂
  rw [← integral_finsetSum _ h₁, ← integral_finsetSum _ h₂, ← integral_sub' h₀ hi,
    ← integral_add' (h₀.sub hi) hj]
  apply integral_mono (h (hf.sub h₃).abs) ((h₀.sub hi).add hj)
  intro x
  simp only [Pi.sub_apply, Pi.add_apply, combine_apply]
  exact pointwise (fun i => hb i x) (hs x) (f x)

end Correlation
end ArchimedeanHeightPairing
