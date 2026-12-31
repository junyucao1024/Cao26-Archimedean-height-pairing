module

public import ArchimedeanHeightPairing.Ricci.Plane
public import ArchimedeanHeightPairing.Symplectic.Metric
import Mathlib.Tactic

/-!
# Euclidean Darboux coordinates for the compact Kähler solver
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Fibre ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ContinuousAlternatingMap TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Elliptic

open Two

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {x : X} {v : V}

namespace Coordinate

variable (d : Coordinate E X)

@[expose] def euclidean : OpenPartialHomeomorph X V :=
  d.e.transHomeomorph basis.toHomeomorph

theorem euclidean_hol (hx : x ∈ d.euclidean.source) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, V) ω d.euclidean x :=
  basis_hol.contDiffAt.contMDiffAt.comp x (d.hol x hx)

theorem euclidean_inv (hv : v ∈ d.euclidean.target) :
    ContMDiffAt 𝓘(ℂ, V) 𝓘(ℂ, E) ω d.euclidean.symm v :=
  (d.inv (basis.symm v) hv).comp v inverse_hol.contDiffAt.contMDiffAt

theorem euclidean_transition (D : Coordinate E X) (hv : v ∈ d.euclidean.target)
    (hx : d.euclidean.symm v ∈ D.euclidean.source) :
    ContDiffAt ℂ ω (D.euclidean ∘ d.euclidean.symm) v :=
  ((D.euclidean_hol hx).comp _ (d.euclidean_inv hv)).contDiffAt

end Coordinate

namespace Symplectic

variable (S : Symplectic E X)

@[expose] def Adapted [ChartedSpace V X] : Prop :=
  ∀ x, chartAt V x = (S.c x).euclidean

theorem atlas :
    ∃ _c : ChartedSpace V X, IsManifold 𝓘(ℂ, V) ω X ∧ S.Adapted := by
  let c : ChartedSpace V X :=
    { atlas := range fun x => (S.c x).euclidean
      chartAt := fun x => (S.c x).euclidean
      mem_chart_source := S.cover
      chart_mem_atlas _ := mem_range_self _ }
  refine ⟨c,?_,fun _ => rfl⟩
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩ z hz
  exact ((S.c p).euclidean_transition (S.c q) hz.1.1 hz.1.2).contDiffWithinAt

variable {S} [ChartedSpace V X] {f : X → ℝ}

namespace Adapted

variable (h : S.Adapted)

include h

theorem hol (x : X) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, V) ω (chartAt V x) x := by
  rw [h x]
  exact (S.c x).euclidean_hol (S.cover x)

theorem inv (x : X) :
    ContMDiffAt 𝓘(ℂ, V) 𝓘(ℂ, E) ω (chartAt V x).symm (chartAt V x x) := by
  rw [h x]
  exact (S.c x).euclidean_inv ((S.c x).euclidean.map_source (S.cover x))

theorem to_solver (hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ) ∞ f x) :
    ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ) ∞ f x :=
  contMDiffAt_iff_source.mpr
    (hf.comp_of_eq (hol_smooth (h.inv x)) ((chartAt V x).left_inv
      (mem_chart_source _ _))).contMDiffWithinAt

theorem from_solver [IsManifold 𝓘(ℂ,V) ω X] (hf : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ) ∞ f x) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ) ∞ f x := by
  let e := chartAt V x
  have hx : x ∈ e.source := mem_chart_source _ _
  have hp : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ e.symm (e x) :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source hx))
  apply ((hf.comp_of_eq hp (e.left_inv hx)).comp x
    (hol_smooth (h.hol x))).congr_of_eventuallyEq
  filter_upwards [e.open_source.eventually_mem hx] with y hy
  exact congrArg f (e.left_inv hy).symm

end Adapted
end Symplectic

end ArchimedeanHeightPairing.Elliptic
