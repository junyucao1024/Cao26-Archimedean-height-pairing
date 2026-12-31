module

public import ArchimedeanHeightPairing.Central.Bounds
public import ArchimedeanHeightPairing.Spectrum.Scales
import Mathlib.Tactic

/-!
# A sufficient condition for the two integral bounds

This applies to any smooth solution and its signed trace, regardless
of the additive constant. Only pointwise bounds and the total area
enter the resulting estimate.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ContDiff Classical Manifold

namespace ArchimedeanHeightPairing.Central

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {D : Degeneration E X 1} {t s z c : ℂ} {V : Frame X}
    {C : Box E D.π 1} {x : X} {U T u : X → ℝ} {α : Form E X}
    {a : ℝ} {b : ℕ → ℂ}

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {M H L : ℝ}

theorem good_of_bounds (G : MetricFibre D s) (hs : s ≠ 0) (ht : ‖s‖ < 1)
    (he : OnFibre D U T s) (hv : G.volume.real univ = L)
    (hm : 0 ≤ M) (hu : ∀ x : level D.π s, |U x.val| ≤ M)
    (hf : ∀ x : level D.π s, |T x.val| ≤ H) :
    Good D U T s (max (L*M*M) (4*Real.pi*(L*H*M))) := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  have hp : Potential G.g (T ∘ Subtype.val) (U ∘ Subtype.val) := G.trace_iff.mp he
  have h₁ := (le_abs_self _).trans (pair_two_bounds (g := G.g) hp.1 hp.1 hm hu hu)
  have h₂ := (le_abs_self _).trans (pair_two_bounds (g := G.g) hp.1 hp.datum hm hu hf)
  rw [show G.g.volume.real univ = L from hv] at h₁ h₂
  refine ⟨hs,ht,he,?_,?_⟩
  · rw [Fibre.μ_eq D G hs]
    simp_rw [pow_two]
    exact h₁.trans (le_max_left _ _)
  rw [Fibre.μ_eq D G hs]
  exact (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 4*Real.pi)).trans (le_max_right _ _)

end ArchimedeanHeightPairing.Central
