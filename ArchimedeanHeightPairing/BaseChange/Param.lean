module

public import ArchimedeanHeightPairing.BaseChange.Local
import Mathlib.Tactic

/-!
# Coordinates on isomorphic smooth fibres

A parametrization of a curve is an analytic disc with a local inverse
obtained from the ambient space. These charts are independent of the
metric chosen to solve the Poisson equation.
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

open ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction ArchimedeanHeightPairing.FibreAnalysis.Spectral
variable {D' : Degeneration B Y 1}

/-- The direction of the map is from the new fibre to the old one. -/
structure FibreMap (D : Degeneration E X 1) (D' : Degeneration B Y 1) (s t : ℂ) where
  e : level D.π s ≃ₜ level D'.π t
  param : ∀ {q : Line → level D.π s} {z : Line}, Param E q z → Param B (e ∘ q) z

variable [IsManifold 𝓘(ℂ, E) ω X] [IsManifold 𝓘(ℂ, B) ω Y]

namespace FibreMap

variable (p : FibreMap D D' s t)

/-- Equality of the restricted forms in the source coordinates. -/
@[expose] def Pulls (α : Form B Y) (β : Form E X) : Prop :=
  ∀ (q : Line → level D.π s) (z : Line), Param E q z →
    β.pull (Subtype.val ∘ q) z axis = α.pull (Subtype.val ∘ p.e ∘ q) z axis

variable {p} {α : Form B Y} {β : Form E X} {a u : level D'.π t → ℝ} {b : level D.π s → ℝ}
    {q : Line → level D.π s} {z : Line} {V : Frame X} {W : Frame Y}

theorem Pulls.weights (h : p.Pulls α β) (ha : IsDensity α D' t a)
    (hb : IsDensity β D s b) (hq : Param E q z)
    (hv : V ∈ D.frames) (hx : (q z).val ∈ V.domain)
    (hw : W ∈ D'.frames) (hy : (p.e (q z)).val ∈ W.domain) :
    b (q z) * weight (D := D) V q z = a (p.e (q z)) * weight (D := D') W (p.e ∘ q) z :=
  (hb _ _ hq V hv hx axis).symm.trans <| (h q z hq).trans <|
    ha _ _ (p.param hq) W hw hy axis

theorem Pulls.potential (h : p.Pulls α β) (ha : IsDensity α D' t a)
    (hb : IsDensity β D s b) (G : MetricFibre D s) (G' : MetricFibre D' t)
    (hu : let := G'.atlas
          let := G'.manifold
          Potential G'.g a u) :
    let := G.atlas
    let := G.manifold
    Potential G.g b (u ∘ p.e) := by
  let := G.atlas
  let := G.manifold
  let := G'.atlas
  let := G'.manifold
  have ht := G'.trace_iff.mpr hu
  have hs : Smooth 1 (u ∘ p.e) := smooth_on_fibre G fun _ _ hq => (ht _ _ (p.param hq)).1
  apply (curvature_iff G hs).mpr
  intro q z hq V hv hx
  obtain ⟨W, hw, hy⟩ := D'.kahler.cover (p.e (q z)).val
  exact (curvature_axis ht (p.param hq) hw hy).trans (h.weights ha hb hq hv hx hw hy).symm

end FibreMap
end ArchimedeanHeightPairing
