module

public import ArchimedeanHeightPairing.Residual.Constant
public import ArchimedeanHeightPairing.Residual.Estimates
public import ArchimedeanHeightPairing.Central.Harmonic
public import ArchimedeanHeightPairing.Central.Assemble
import Mathlib.Tactic

/-!
# Arbitrary choices of rescaled remainders

Allow the zero pair as well. This covers the central fibre, fibres
with no positive small mode and parameters at which there is no
counterexample to the uniform estimate.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ContDiff Classical Manifold

namespace ArchimedeanHeightPairing.Branches

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {D : Degeneration E X 1} {t s z c : ℂ} {V : Frame X}
    {C : Box E D.π 1} {x : X} {U T u : X → ℝ} {α : Form E X}
    {a : ℝ} {b : ℕ → ℂ}

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {R : Resolution B Y D 0}
    {A : Branches B R.π} {i : A.Index} [T2Space X] [T2Space Y]
    [IsManifold 𝓘(ℂ,B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

open Central Correlation Resolution

variable (A)

/-- A rescaled remainder with the density of its negative curvature.
We specify both functions independently of the choice of atlas. -/
structure Selection (A : Branches B R.π) (s : ℂ) where
  val : level D.π (s+0) → ℝ
  source : level D.π (s+0) → ℝ
  spec : (val = 0 ∧ source = 0) ∨
    (s ≠ 0 ∧ ∃ G : MetricFibre D (s+0),
      let := G.atlas
      let := G.manifold
      let := G.compact
      ∃ (W : Eigenbasis G.g) (j : ℕ), 0 < j ∧ j < Fintype.card (Irreducible D) ∧
        val = Real.sqrt (logLength s) • residual W (fun J => A.extended.upsilon J s) j ∧
        source = curvature G.g val)

namespace Selection

instance (s : ℂ) : Inhabited (A.Selection s) := ⟨⟨0,0,.inl ⟨rfl,rfl⟩⟩⟩

variable {A} (P : ∀ s, A.Selection s)

@[expose] def potential := Central.assemble D (fun s => (P s).val)
@[expose] def densityTotal := Central.assemble D (fun s => (P s).source)

omit [SecondCountableTopology X] [BorelSpace X] in
theorem zero (hx : D.π x = 0) : densityTotal P x = 0 := by
  have he := ((P (D.π x)).spec.resolve_right fun h => h.1 hx).2
  rw [densityTotal,Central.assemble,he,Pi.zero_apply]

variable (hr : Reduced D)
include hr

theorem bounds : ∃ L : ℝ, ∀ᶠ s in 𝓝[≠] (0:ℂ), Good D (potential P) (densityTotal P) s L := by
  obtain ⟨H,hH,he⟩ := A.extended.approximate_eigenfunctions hr
  refine ⟨2*H,?_⟩
  filter_upwards [admissible_near R.inside, he,
    tendsto_logLength.eventually (eventually_gt_atTop 0)] with s hs ha hl
  suffices Good D (potential P) (densityTotal P) (s+0) (2*H) by rwa [add_zero] at this
  rcases (P s).spec with ⟨hv,ht⟩ | ⟨_,G,hG⟩
  · obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
    refine Good.zero G hs.2.1 hs.2.2 (by positivity) (fun x => ?_) (fun x => ?_)
    · rw [potential,Central.assemble_eq,hv,Pi.zero_apply]
    rw [densityTotal,Central.assemble_eq,ht,Pi.zero_apply]
  let := G.atlas
  let := G.manifold
  let := G.compact
  obtain ⟨W,j,_,hj,hv,ht⟩ := hG
  have h := ha G W
  have hu : Smooth 1 (P s).val := hv.symm ▸ ((h.smooth j).smul (Real.sqrt (logLength s)))
  have hp : Potential G.g (densityTotal P ∘ Subtype.val) (potential P ∘ Subtype.val) := by
    rw [densityTotal,potential,Central.assemble_restrict,Central.assemble_restrict,ht]
    exact potential_curvature _ hu
  have hb := residual_bounds h hl hj
  dsimp only at hb
  rw [← hv,← ht] at hb
  refine ⟨hs.2.1,hs.2.2,G.trace_iff.mpr hp,?_,?_⟩
  · rw [Fibre.μ_eq D G hs.2.1]
    simp_rw [potential,Central.assemble_eq,pow_two]
    exact hb.1.trans (by linarith)
  rw [Fibre.μ_eq D G hs.2.1]
  simp_rw [potential,densityTotal,Central.assemble_eq]
  exact hb.2

end Selection

end ArchimedeanHeightPairing.Branches
