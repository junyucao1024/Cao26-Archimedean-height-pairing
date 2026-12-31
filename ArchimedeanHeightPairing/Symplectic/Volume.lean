module

public import ArchimedeanHeightPairing.Symplectic.Plane
import Mathlib.Tactic

/-!
# The holomorphic volume form of a K3 surface

We specify a nowhere vanishing holomorphic two-form by Darboux charts.
Their transition determinants equal one. Hence every holomorphic map
from a bidisc has a well-defined holomorphic Jacobian relative to this
form, without any choice of coordinates on the target.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    {s w z : ℂ} {f : X → ℝ}

namespace Elliptic

variable {F : Surface E X} {P : Over E F.π} {t : ℂ → ℂ}

variable {x : X} {u v : Plane} {p : Plane → X}

structure Coordinate (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] where
  e : OpenPartialHomeomorph X Plane
  hol : ∀ x ∈ e.source, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Plane) ω e x
  inv : ∀ z ∈ e.target, ContMDiffAt 𝓘(ℂ, Plane) 𝓘(ℂ, E) ω e.symm z

structure Symplectic (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] where
  c : X → Coordinate E X
  cover : ∀ x, x ∈ (c x).e.source
  area : ∀ x y w, w ∈ (c x).e.source → w ∈ (c y).e.source →
    Two.jac ((c y).e ∘ (c x).e.symm) ((c x).e w) = 1

namespace Coordinate

variable (d : Coordinate E X)

theorem rep (hx : p v ∈ d.e.source) (hp : ContMDiffAt 𝓘(ℂ, Plane) 𝓘(ℂ, E) ω p v) :
    ContDiffAt ℂ ω (d.e ∘ p) v := ((d.hol _ hx).comp v hp).contDiffAt

theorem undo (hx : p v ∈ d.e.source) (hp : ContinuousAt p v) :
    d.e.symm ∘ d.e ∘ p =ᶠ[𝓝 v] p := by
  filter_upwards [hp.eventually (d.e.open_source.eventually_mem hx)] with z hz
  exact d.e.left_inv hz

theorem transition (D : Coordinate E X) (h : x ∈ d.e.source) (h' : x ∈ D.e.source) :
    ContDiffAt ℂ ω (D.e ∘ d.e.symm) (d.e x) :=
  ((D.hol _ h').comp_of_eq (d.inv _ (d.e.map_source h)) (d.e.left_inv h)).contDiffAt

end Coordinate

namespace Symplectic

variable (S : Symplectic E X)

@[expose] def jac (p : Plane → X) (v : Plane) :=
  Two.jac ((S.c (p v)).e ∘ p) v

theorem jac_chart (hp : ContMDiffAt 𝓘(ℂ, Plane) 𝓘(ℂ, E) ω p v) (hx : p v ∈ (S.c x).e.source) :
    S.jac p v = Two.jac ((S.c x).e ∘ p) v := by
  let D := S.c x
  let d := S.c (p v)
  have h : p v ∈ d.e.source := S.cover _
  have hu := d.undo h hp.continuousAt
  have ht := d.transition D h hx
  have he : D.e ∘ p =ᶠ[𝓝 v] (D.e ∘ d.e.symm) ∘ (d.e ∘ p) := hu.symm.fun_comp D.e
  rw [Two.congr he, Two.chain ((d.rep h hp).differentiableAt (by simp))
    (ht.differentiableAt (by simp))]
  change _ = Two.jac ((S.c x).e ∘ (S.c (p v)).e.symm) ((S.c (p v)).e (p v)) * _
  rw [S.area _ _ _ h hx, one_mul]
  rfl

variable [IsManifold 𝓘(ℂ, E) ω X]

theorem analytic (hp : ContMDiffAt 𝓘(ℂ, Plane) 𝓘(ℂ, E) ω p v) :
    AnalyticAt ℂ (S.jac p) v := by
  let d := S.c (p v)
  have h : p v ∈ d.e.source := S.cover _
  apply (Two.hol (d.rep h hp)).congr
  filter_upwards [holomorphic_near hp, hp.continuousAt.eventually
    (d.e.open_source.eventually_mem h)] with w hw he
  exact (S.jac_chart hw he).symm

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem nonzero (hp : ContMDiffAt 𝓘(ℂ, Plane) 𝓘(ℂ, E) ω p v) {q : X → Plane}
    (hq : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Plane) ω q (p v)) (he : q ∘ p =ᶠ[𝓝 v] id) :
    S.jac p v ≠ 0 := by
  let d := S.c (p v)
  have h : p v ∈ d.e.source := S.cover _
  have ht := (hq.comp_of_eq (d.inv _ (d.e.map_source h)) (d.e.left_inv h)).contDiffAt
  exact Two.nonsingular (h := q ∘ d.e.symm)
    ((d.rep h hp).differentiableAt (by simp)) (ht.differentiableAt (by simp))
    (((d.undo h hp.continuousAt).fun_comp q).trans he)

end Symplectic
end Elliptic
end ArchimedeanHeightPairing
