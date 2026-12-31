module

public import ArchimedeanHeightPairing.Model.Tests
public import ArchimedeanHeightPairing.Model.Dirichlet
import Mathlib.Tactic

/-!
# Logarithmic decay of the Dirichlet energy

Integration by parts for the uncut potential costs only one factor of
the logarithm. Taking its ratio with the base logarithm saves two.
The fixed scalar cutoff has uniformly bounded derivative.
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

namespace Branches.Labels

variable {R : Resolution B Y D 0} {A : Branches B R.π}
    [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [T2Space Y]
    [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y]
    (L : A.Labels)

variable [MeasurableSpace X] [BorelSpace X]

theorem ratio_energy (C : Irreducible D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ G : MetricFibre D (s+0),
      let := G.atlas
      let := G.manifold
      let := G.compact
      Smooth 1 (L.ratio C s) ∧ dirichlet G.g (L.ratio C s) ≤ K / logLength s := by
  let U := L.profile C
  obtain ⟨M, hm, hM⟩ := A.bounded U.smooth
  obtain ⟨P, hp, hP⟩ := R.bridge_bound U.L
  refine ⟨Real.pi * M * P / 2, by positivity, ?_⟩
  filter_upwards [hM, hP, U.potential, admissible_near R.inside,
    tendsto_logLength.eventually (eventually_gt_atTop 0)] with s h₁ h₂ h₃ hs hL G
  let := G.atlas
  let := G.manifold
  let := G.compact
  have hu := h₃ G
  have he : L.ratio C s = (ell s)⁻¹ • R.lifted U.L.H s := by
    ext x
    exact div_eq_inv_mul _ _
  have hb := pair_bound G.g hu.datum.continuous hu.smooth.continuous h₂
  rw [Resolution.mass, vol_eq hs G] at h₁
  have hh : Heat.mass G.g (R.den s U.γ) ≤ M := h₁
  have h₄ := (le_abs_self _).trans (hb.trans
    (mul_le_mul_of_nonneg_right hh (mul_nonneg hp hL.le)))
  dsimp only
  rw [he]
  refine ⟨hu.smooth.smul _, ?_⟩
  rw [Dirichlet.scale G.g hu.smooth, dirichlet, ← hu.energy,
    Spectral.pair_comm G.g, ell_length]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₄
    (by positivity : 0 ≤ 2 * Real.pi)) (sq_nonneg ((-2 * logLength s)⁻¹))).trans
  exact le_of_eq (by field_simp)

theorem energy (C : Irreducible D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ G : MetricFibre D (s+0),
      let := G.atlas
      let := G.manifold
      let := G.compact
      Smooth 1 (L.upsilon C s) ∧ dirichlet G.g (L.upsilon C s) ≤ K / logLength s := by
  obtain ⟨P, _, hp⟩ := ArchimedeanHeightPairing.Model.deriv_bound
  obtain ⟨K, hk, h⟩ := L.ratio_energy C
  refine ⟨A.weight C ^ 2 * (P ^ 2 * K), by positivity, ?_⟩
  filter_upwards [h] with s hs G
  let := G.atlas
  let := G.manifold
  let := G.compact
  obtain ⟨hu, he⟩ := hs G
  have hv := Dirichlet.step_smooth hu
  dsimp only
  rw [show L.upsilon C s = A.weight C • (ArchimedeanHeightPairing.Model.step ∘ L.ratio C s) from rfl]
  refine ⟨hv.smul _, ?_⟩
  rw [Dirichlet.scale G.g hv, mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((Dirichlet.step G.g hu hp).trans
    (mul_le_mul_of_nonneg_left he (sq_nonneg _))) (sq_nonneg _)

end Branches.Labels
end ArchimedeanHeightPairing
