module

public import ArchimedeanHeightPairing.Vertical.Annulus
import Mathlib.Tactic

/-!
# Vertical logarithmic potentials

The value aᵢ is the coefficient *per unit of fibre multiplicity*.
Near a generic point of the component the logarithmic order is mᵢaᵢ.
The curvature is an ordinary smooth form after removal of the
logarithms. It has fibre integral zero by Stokes' theorem.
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

open ArchimedeanHeightPairing.LocalGeometry.Snc Resolution

namespace Branches

variable {R : Resolution B Y D t} {A : Branches B R.π} {i : level R.π 0}
    {v : A.Point → ℝ} {r : ℝ} {F : DiscForm Y} {H p q w : Y → ℝ}

open ArchimedeanHeightPairing.FibreAnalysis.Spectral

variable {a b : A.Index → ℝ}

/-- A vertical correction, specified locally by the logarithmic
presentation and globally by its fibrewise curvature. -/
structure Vertical (a : A.Index → ℝ) where
  L : A.Bridge (a ∘ A.label)
  γ : DiscForm Y
  smooth : ∀ y, DiscForm.SmoothAt B γ y
  potential : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ G : MetricFibre D (s + t),
    let := G.atlas
    let := G.manifold
    Potential G.g (R.den s γ) (R.lifted L.H s)

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [T2Space Y]
    [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y]

theorem vertical_exists (a : A.Index → ℝ) : Nonempty (Vertical a) := by
  have ha := A.constants_smooth a
  obtain ⟨L⟩ := A.bridge_exists _ ha
  obtain ⟨F, J, hF, hJ, _, hh, he⟩ := L.decompose ha
  refine ⟨L, J, hJ, ?_⟩
  filter_upwards [admissible_near R.inside, R.eventually_potential hF hJ hh] with s hs h G
  have hz : R.Traces s F 0 := by
    intro q z hq V _ _
    rw [he a rfl _ _ (R.up_hol hs.1 hq.1), Pi.zero_apply, mul_zero]
  simpa only [hz.den_eq G, smul_zero, zero_add] using h G

@[expose] def vertical (a : A.Index → ℝ) : Vertical a := Classical.choice (vertical_exists a)

namespace Vertical

variable (U : Vertical a) (W : Vertical b)
variable [MeasurableSpace X] [BorelSpace X]

omit [T2Space Y] [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y] in
theorem fibre_zero : ∀ᶠ s in 𝓝[≠] (0 : ℂ), R.total U.γ s = 0 := by
  filter_upwards [admissible_near R.inside, U.potential] with s hs hu
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  let := G.atlas
  let := G.manifold
  let := G.compact
  rw [Resolution.total, vol_eq hs G]
  exact (hu G).degree

theorem degree : A.total (A.deg U.γ) = 0 := A.total_zero U.smooth U.fibre_zero

theorem expansion (hF : ∀ y, DiscForm.SmoothAt B F y) :
    Expansion (R.integral F U.L.H) (A.total fun j => a j * A.deg F j) :=
  logarithmic_constant U.L hF

omit [T2Space Y] [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y] in
theorem exchange : R.integral W.γ U.L.H =ᶠ[𝓝[≠] (0 : ℂ)] R.integral U.γ W.L.H := by
  filter_upwards [admissible_near R.inside, U.potential, W.potential] with s hs hu hw
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  let := G.atlas
  let := G.manifold
  let := G.compact
  rw [Resolution.integral, Resolution.integral, vol_eq hs G]
  exact (hu G).symmetry (hw G)

theorem symmetry : (A.total fun j => a j * A.deg W.γ j) =
    A.total fun j => b j * A.deg U.γ j :=
  tendsto_nhds_unique (((U.expansion W.smooth).congr (U.exchange W)).scaled)
    (W.expansion U.smooth).scaled

omit [T2Space Y] [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y] in
theorem nonnegative : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 0 ≤ R.integral U.γ U.L.H s := by
  filter_upwards [admissible_near R.inside, U.potential] with s hs hu
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  let := G.atlas
  let := G.manifold
  let := G.compact
  rw [Resolution.integral, vol_eq hs G]
  exact (hu G).nonneg

theorem negative : (A.total fun j => a j * A.deg U.γ j) ≤ 0 := by
  apply le_of_tendsto (U.expansion U.smooth).scaled
  filter_upwards [U.nonnegative, ell_tendsto.eventually (eventually_lt_atBot 0)] with s hs h
  exact div_nonpos_of_nonneg_of_nonpos hs h.le

end Vertical
end Branches
end ArchimedeanHeightPairing
