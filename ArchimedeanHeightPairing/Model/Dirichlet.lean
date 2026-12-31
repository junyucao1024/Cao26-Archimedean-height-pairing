module

public import ArchimedeanHeightPairing.Model.Step
public import ArchimedeanHeightPairing.Spectrum.Low
public import CalabiYau.MongeAmpere.Estimates.C0.SubsolutionIteration
import Mathlib.Tactic

/-!
# Dirichlet form estimates for compositions and finite sums

The complex Laplacian convention is the one in ArchimedeanHeightPairing.FibreAnalysis. This
fixes the factor in the integration by parts formula.
-/

public section
noncomputable section

open Set Filter MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace Line M]
    [IsManifold 𝓘(ℂ, Line) ω M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
    {g : KahlerForm 1 M} {a b u v : M → ℝ} {N i : ℕ} {B : Eigenbasis g}

open Heat

@[expose] def dirichlet (g : KahlerForm 1 M) (u : M → ℝ) :=
  ∫ x, g.gradNormSq u x ∂g.volume

namespace Dirichlet

omit [BorelSpace M] in
theorem nonneg (g : KahlerForm 1 M) (u : M → ℝ) : 0 ≤ dirichlet g u :=
  integral_nonneg (g.gradNormSq_nonneg u)

theorem eq (g : KahlerForm 1 M) (hu : Smooth 1 u) :
    dirichlet g u = -pair g u (g.laplacian u) := by
  rw [dirichlet, pair, g.integral_mul_laplacian_self hu, neg_neg]

theorem scale (g : KahlerForm 1 M) (hu : Smooth 1 u) (c : ℝ) :
    dirichlet g (c • u) = c ^ 2 * dirichlet g u := by
  rw [eq g (hu.smul c), eq g hu, g.laplacian_smul hu, pair_smul_left, pair_smul_right]
  ring

omit [IsManifold 𝓘(ℂ, Line) ω M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
    [CompactSpace M] in
theorem step_smooth (hu : Smooth 1 u) : Smooth 1 (ArchimedeanHeightPairing.Model.step ∘ u) :=
  ArchimedeanHeightPairing.Model.smooth.contMDiff.comp hu

theorem step (g : KahlerForm 1 M) (hu : Smooth 1 u) {C : ℝ}
    (hc : ∀ x, |deriv ArchimedeanHeightPairing.Model.step x| ≤ C) :
    dirichlet g (ArchimedeanHeightPairing.Model.step ∘ u) ≤ C ^ 2 * dirichlet g u := by
  rw [dirichlet, dirichlet, ← integral_const_mul]
  apply integral_mono (Poisson.integrable g (g.contMDiff_gradNormSq (step_smooth hu)).continuous)
    ((Poisson.integrable g (g.contMDiff_gradNormSq hu).continuous).const_mul _)
  intro x
  rw [g.gradNormSq_comp hu ArchimedeanHeightPairing.Model.smooth]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hc _).trans (le_abs_self _)))
    (g.gradNormSq_nonneg u _)

theorem sub (g : KahlerForm 1 M) (hu : Smooth 1 u) (hv : Smooth 1 v) :
    dirichlet g (u - v) = dirichlet g u + dirichlet g v + 2 * pair g u (g.laplacian v) := by
  have hd : g.laplacian (u - v) = g.laplacian u - g.laplacian v := by
    simpa only [neg_one_smul, sub_eq_add_neg] using
      (g.laplacian_add hu (hv.smul (-1))).trans (congrArg (g.laplacian u + ·)
        (g.laplacian_smul hv (-1)))
  have hu' := (g.contMDiff_laplacian hu).continuous
  have hv' := (g.contMDiff_laplacian hv).continuous
  rw [eq g (u := u - v) (hu.sub hv), hd, pair_sub g hu.continuous hv.continuous (hu'.sub hv'),
    pair_neg_second g hu.continuous hu' hv', pair_neg_second g hv.continuous hu' hv',
    eq g hu, eq g hv, Spectral.pair_comm g v (g.laplacian u), ← green g hu hv]
  ring

theorem cross (g : KahlerForm 1 M) (hu : Smooth 1 u) (hv : Smooth 1 v) :
    -pair g u (g.laplacian v) ≤ (dirichlet g u + dirichlet g v) / 2 := by
  have h := nonneg g (u - v)
  rw [sub g hu hv] at h
  linarith

theorem sum [Fintype ι] (g : KahlerForm 1 M) {f : ι → M → ℝ}
    (hf : ∀ i, Smooth 1 (f i)) :
    dirichlet g (∑ i, f i) ≤ Fintype.card ι * ∑ i, dirichlet g (f i) := by
  have hd (i : ι) := g.contMDiff_laplacian (hf i)
  rw [eq g (smooth_sum _ hf), laplacian_sum g _ hf, pair_sum g _ hf (smooth_sum _ hd),
    ← Finset.sum_neg_distrib]
  calc
    _ ≤ ∑ i, ∑ j, (dirichlet g (f i) + dirichlet g (f j)) / 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Spectral.pair_comm g, pair_sum g _ hd (hf i), ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Spectral.pair_comm g]
      exact cross g (hf i) (hf j)
    _ = _ := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      ring

end Dirichlet
end ArchimedeanHeightPairing
