module

public import ArchimedeanHeightPairing.Primitive.Index
import Mathlib.Tactic

/-!
# Relative traces of smooth forms

Local potentials identify the trace with a local scalar Laplacian.
The trace of a nonzero semipositive form has positive integral.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Fibre ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ContinuousAlternatingMap TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Elliptic

open Two ArchimedeanHeightPairing.LocalGeometry.TestFunction

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {α β Ω : Form E X} {f : X → ℝ} {x : X}
    {S : Symplectic E X} {A B : FormField V X 2}


namespace Symplectic

open scoped ComplexOrder

@[expose] def Negative (S : Symplectic E X) (α : Form E X) : Prop :=
  ∀ x, S.density α x ≤ 0 ∧ (S.density α x = 0 →
    ∀ v : TangentSpace 𝓘(ℂ,E) x, α.eval ⟨x,v⟩ = 0)

namespace Presents

theorem nonneg (h : S.Presents α A) (hp : ∀ w, 0 ≤ α.eval w) (x : X) :
    (A x).IsNonneg := by
  refine ⟨(h x).1,fun v => ?_⟩
  obtain ⟨v,rfl⟩ := basis.surjective v
  change 0 ≤ quadratic (A x) v
  rw [← (h x).2]
  exact hp _

theorem index (h : S.Presents α A) {g : Field} (hg : g.IsPositive) (x : X)
    (ht : relTrace g (A x) = 0) : S.density α x ≤ 0 ∧ (S.density α x = 0 →
      ∀ v : TangentSpace 𝓘(ℂ,E) x, α.eval ⟨x,v⟩ = 0) := by
  have hh := Two.index hg (h x).1 ht
  rw [h.determinant]
  refine ⟨hh.1,fun hz v => ?_⟩
  rw [(S.c x).eval_inverse (S.cover x)]
  exact ((h x).2 _).trans (hh.2 hz _)

theorem trace_pos (h : S.Presents α A) {g : Field} (hg : g.IsPositive) (hp : ∀ w, 0 ≤ α.eval w)
    {x : X} {v : TangentSpace 𝓘(ℂ,E) x} (hv : α.eval ⟨x,v⟩ ≠ 0) :
    0 < relTrace g (A x) := by
  have ha := h.nonneg hp x
  refine lt_of_le_of_ne' (relTrace_nonneg hg ha) (fun hz => ?_)
  obtain ⟨hle,hzero⟩ := h.index hg x hz
  apply hv
  apply hzero _ v
  rw [h.determinant] at hle ⊢
  exact le_antisymm hle (RCLike.nonneg_iff.mp (isNonneg_iff.mp ha).2.det_nonneg).1

end Presents

variable [ChartedSpace V X] [IsManifold 𝓘(ℂ,V) ω X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]

@[expose] def trace (G : KahlerForm 2 X) (A : FormField V X 2) (x : X) :=
  relTrace (G x) (A x)

omit [MeasurableSpace X] [BorelSpace X] [T2Space X] [CompactSpace X] in
theorem trace_smooth (G : KahlerForm 2 X) (hA : LocallyPotential A) :
    Smooth 2 (trace G A) := by
  intro x
  obtain ⟨u,hu,he⟩ := hA x
  refine (KahlerForm.contMDiff_laplacian (ω₀ := G) hu x).congr_of_eventuallyEq ?_
  filter_upwards [he] with y hy
  rw [trace, hy]
  rfl

theorem trace_mass (G : KahlerForm 2 X) (h : S.Presents α A) (hA : LocallyPotential A)
    (hp : ∀ w, 0 ≤ α.eval w) (hn : ∃ w, α.eval w ≠ 0) :
    0 < ∫ x, trace G A x ∂G.volume := by
  obtain ⟨⟨x,v⟩,hv⟩ := hn
  have hc := (trace_smooth G hA).continuous
  exact integral_pos_of_integrable_nonneg_ne_zero hc (Poisson.integrable G hc)
    (fun y => relTrace_nonneg (G.isPositive' y) (h.nonneg hp y))
    (h.trace_pos (G.isPositive' x) hp hv).ne'

end Symplectic

end ArchimedeanHeightPairing.Elliptic
