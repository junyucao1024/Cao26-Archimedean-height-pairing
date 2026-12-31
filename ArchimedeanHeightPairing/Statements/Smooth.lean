module

public import ArchimedeanHeightPairing.Smooth.Family
import Mathlib.Tactic

/-!
# Smoothness over the punctured disc

The potential is jointly smooth on the total space away from the
central level. The height assertion uses no triviality assumption
on the second form once a height has been specified.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Classical

namespace ArchimedeanHeightPairing

open MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Manifold

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {D : Degeneration E X 1} {s t : ℂ} {V : Frame X} {α β : Form E X}
    {a b u : level D.π t → ℝ} {p : X → ℝ}
variable [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

theorem smooth_potential (hα : FibreTrivial D α) :
    ∃ U : X → ℝ, (∀ x, D.π x ≠ 0 → ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ) ∞ U x) ∧
      ∀ t : ℂ, t ≠ 0 → ‖t‖ < 1 →
        TraceEq E 1 D.π D.frames t (U ∘ Subtype.val) (fun x =>
          -(2 * Real.pi) * Fibre.density D α t x) ∧
        (∫ x : level D.π t, U x.val ∂Fibre.μ D t) = 0 := by
  obtain ⟨U,hU⟩ := Regular.family_exists hα
  exact ⟨U,fun _ hx => hU.smooth hx,hU⟩

theorem Height.smooth {h : ℂ → ℝ} (hh : Height D α β h) (hα : FibreTrivial D α)
    (hs : s ≠ 0) (ht : ‖s‖ < 1) : ContDiffAt ℝ ∞ h s := by
  obtain ⟨_,hU⟩ := Regular.family_exists hα
  exact hU.height hh hs ht

end ArchimedeanHeightPairing
