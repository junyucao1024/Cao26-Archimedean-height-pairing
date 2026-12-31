module

public import ArchimedeanHeightPairing.Correlation.Rate
import Mathlib.Tactic

/-!
# Moments in the component-neutral case

Use the expansion of the small eigenfunctions on the reduced fibre.
Every model moment is small because its component integral is zero.
The remaining integral is controlled by the rescaled remainder test.
All estimates hold for every choice of orthonormal eigenbasis.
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
open scoped Classical

namespace Branches

variable {R : Resolution B Y D 0} (A : Branches B R.π)
    [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [T2Space Y]
    [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y]

open Correlation

variable [MeasurableSpace X] [BorelSpace X]

variable [SecondCountableTopology X]


theorem Labels.scaled_moment_of_residual {A : Branches B R.π} (L : A.Labels)
     {α : Form E X} (h : Reduced D) (hz : A.deg (R.ambient α) = 0)
    (hres : ∀ {δ : ℝ}, 0 < δ →
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ G : MetricFibre D (s+0),
      let := G.atlas
      let := G.manifold
      let := G.compact
      ∀ W : Eigenbasis G.g, ∀ j, 0 < j → j < Fintype.card (Irreducible D) →
        Real.sqrt (logLength s) *
          |pair G.g (residual W (fun C => L.upsilon C s) j) (R.den s (R.ambient α))| < δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ G : MetricFibre D (s+0),
      let := G.atlas
      let := G.manifold
      let := G.compact
      ∀ W : Eigenbasis G.g, ∀ j, 0 < j → j < Fintype.card (Irreducible D) →
        Real.sqrt (logLength s) * |pair G.g (R.den s (R.ambient α)) (W.vec j)| < ε := by
  have hp := half_pos hε
  let C := (Fintype.card (Irreducible D) : ℝ) * 2
  obtain ⟨_, _, hap⟩ := L.approximate_eigenfunctions h
  obtain ⟨_, _, he⟩ := L.uniform_tests
  have hf := R.ambient_smooth α
  filter_upwards [admissible_near R.inside, hap, he, hres hp,
    eventually_all.mpr (L.model_rate hf (A.supported α)), tendsto_logLength.eventually (eventually_gt_atTop 0),
    (Real.tendsto_sqrt_atTop.comp tendsto_logLength).eventually (eventually_gt_atTop (C / (ε/2)))]
    with s hs ha he' hr hm hl hc G
  let := G.atlas
  let := G.manifold
  let := G.compact
  dsimp only
  intro W j hj hj'
  let f := fun k => L.upsilon k s
  let a := R.den s (R.ambient α)
  have bound : |leading W f (fun k => pair G.g (f k) a) j| ≤ C / logLength s := by
    unfold leading
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _k : Irreducible D, 2 / logLength s := by
        apply Finset.sum_le_sum
        intro k _
        have hk : |pair G.g (f k) a| ≤ 1 / logLength s := by
          simpa only [f, a, A.coefficients_eq, hz, Pi.zero_apply, mul_zero, sub_zero] using hm k G
        rw [abs_mul]
        exact (mul_le_mul ((ha G W).bounded j k).le hk (abs_nonneg _) zero_le_two).trans_eq
          (by ring)
      _ = _ := by simp [C, mul_div_assoc]
  have hmodel : Real.sqrt (logLength s) * (C / logLength s) < ε/2 := by
    dsimp only [Function.comp_apply] at hc
    have h' := mul_lt_mul_of_pos_left ((div_lt_iff₀' hp).mp hc) (Real.sqrt_pos.mpr hl)
    rw [mul_left_comm _ (ε/2), Real.mul_self_sqrt hl.le] at h'
    rwa [← mul_div_assoc, div_lt_iff₀ hl]
  rw [Correlation.split W (he' G).smooth (R.den_smooth hs hf G)]
  have hb := mul_le_mul_of_nonneg_left ((abs_add_le _ (pair G.g (residual W f j) a)).trans
    (add_le_add_left bound _)) (Real.sqrt_nonneg (logLength s))
  rw [mul_add] at hb
  exact hb.trans_lt ((add_lt_add hmodel (hr G W j hj hj')).trans_eq (add_halves ε))

theorem scaled_moment {α : Form E X} (h : Reduced D) (hz : A.deg (R.ambient α) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ G : MetricFibre D (s+0),
      let := G.atlas
      let := G.manifold
      let := G.compact
      ∀ W : Eigenbasis G.g, ∀ j, 0 < j → j < Fintype.card (Irreducible D) →
        Real.sqrt (logLength s) * |pair G.g (R.den s (R.ambient α)) (W.vec j)| < ε :=
  A.isolated.scaled_moment_of_residual h hz (A.scaled_residual α h) hε

end Branches
end ArchimedeanHeightPairing
