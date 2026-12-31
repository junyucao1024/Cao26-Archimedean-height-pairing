module

public import ArchimedeanHeightPairing.Ricci.Forms
import Mathlib.Tactic

/-!
# The density relative to the holomorphic volume form

In the determinant quotient no derivative of the chosen chart
as a function of its centre occurs. Around any point we compute
in one fixed chart.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Fibre ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ContinuousAlternatingMap TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Elliptic

open Two
open scoped ComplexOrder

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {α β Ω : Form E X} {f : X → ℝ} {x : X}
    {S : Symplectic E X} {A : FormField V X 2} {p : Plane → X} {v : Plane}

namespace Symplectic

@[expose] def density (S : Symplectic E X) (α : Form E X) (x : X) :=
  Gram.det (α.pull (S.c x).e.symm ((S.c x).e x)) / 4

namespace Presents

theorem determinant (h : S.Presents α A) (x : X) :
    S.density α x = (A x).coeffMatrix.det.re := by
  rw [density,funext (h x).2,gram (h x).1]
  ring

theorem positive_density (h : S.Presents Ω A) (hΩ : Ω.Positive) (x : X) :
    0 < S.density Ω x := by
  rw [h.determinant]
  exact (RCLike.pos_iff.mp (isPositive_iff.mp (h.positive.mp hΩ x)).2.det_pos).1

theorem pull (h : S.Presents α A) (hp : ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,E) ω p v) :
    α.pull p v = fun w => quadratic (A (p v)) (fderiv ℂ ((S.c (p v)).e ∘ p) v w) := by
  let d := S.c (p v)
  have hx : p v ∈ d.e.source := S.cover _
  funext w
  refine (α.pull_congr (d.undo hx hp.continuousAt).symm w).trans ?_
  rw [α.pull_comp (d.rep hx hp) (d.inv _ (d.e.map_source hx))]
  exact (h (p v)).2 _

theorem jacobian (h : S.Presents α A) (hp : ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,E) ω p v) :
    Gram.det (α.pull p v) = 4 * S.density α (p v) * ‖S.jac p v‖^2 := by
  rw [h.pull hp,volume_comp (h (p v)).1,h.determinant]
  rfl

theorem local_density (h : S.Presents α A) (i : X) (hx : x ∈ (S.c i).e.source) :
    S.density α x = Gram.det (α.pull (S.c i).e.symm ((S.c i).e x)) / 4 := by
  rw [h.jacobian ((S.c i).inv _ ((S.c i).e.map_source hx)),
    jac,Two.jac, (S.c i).e.left_inv hx]
  rw [← Two.jac,S.area i x x hx (S.cover x),norm_one]
  ring

theorem smooth (h : S.Presents α A) : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ (S.density α) := by
  intro x
  let d := S.c x
  have hx : x ∈ d.e.source := S.cover x
  have hs (w : Plane) : ContDiffAt ℝ ∞ (fun z => α.pull d.e.symm z w) (d.e x) :=
    α.pull_fixed (d.inv _ (d.e.map_source hx)) w
  have hg : ContDiffAt ℝ ∞ (fun z => Gram.det (α.pull d.e.symm z) / 4) (d.e x) := by
    unfold Gram.det
    fun_prop
  refine (hg.contMDiffAt.comp x (hol_smooth (d.hol _ hx))).congr_of_eventuallyEq ?_
  filter_upwards [d.e.open_source.eventually_mem hx] with y hy
  exact h.local_density x hy

end Presents
end Symplectic

end ArchimedeanHeightPairing.Elliptic
