module

public import ArchimedeanHeightPairing.Central.Bounds
import Mathlib.Tactic

/-!
# Assembling fibrewise choices into functions on the total space

Use the same transport for the rescaled low remainders and the
high-frequency potential. No regularity of the choice of basis in
the base parameter is required.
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

@[expose] def assemble (D : Degeneration E X 1)
    (f : ∀ s : ℂ, level D.π (s+0) → ℝ) (x : X) :=
  f (D.π x) ⟨x,(add_zero _).symm⟩

omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem assemble_eq (f : ∀ s : ℂ, level D.π (s+0) → ℝ) (x : level D.π (s+0)) :
    assemble D f x.val = f s x := by
  obtain ⟨x,hx⟩ := x
  obtain rfl : D.π x = s := (show D.π x = s+0 from hx).trans (add_zero _)
  rfl


omit [IsManifold 𝓘(ℂ,E) ω X] in
theorem assemble_restrict (f : ∀ s : ℂ, level D.π (s+0) → ℝ) (s : ℂ) :
    assemble D f ∘ (Subtype.val : level D.π (s+0) → X) = f s :=
  funext (assemble_eq f)

end ArchimedeanHeightPairing.Central
