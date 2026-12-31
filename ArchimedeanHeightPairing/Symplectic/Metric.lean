module

public import ArchimedeanHeightPairing.Symplectic.Period
public import ArchimedeanHeightPairing.Hodge.Closed
import Mathlib.Tactic

/-!
# Testing a metric on the Hamiltonian vector

A fibrewise flat metric assigns a constant length to the vertical
Hamiltonian vector on each smooth elliptic fibre. The local expression
of this length is continuous across a singular fibre as well.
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

namespace Coordinate

variable (d : Coordinate E X)

theorem injective (hu : u ∈ d.e.target) :
    Function.Injective (mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ, E) d.e.symm u) := by
  have he : d.e ∘ d.e.symm =ᶠ[𝓝 u] id := by
    filter_upwards [d.e.open_target.eventually_mem hu] with v hv
    exact d.e.right_inv hv
  have h : mfderiv 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) (d.e ∘ d.e.symm) u =
      ContinuousLinearMap.id ℂ Plane := by
    rw [mfderiv_eq_fderiv, he.fderiv_eq, fderiv_id]
    rfl
  rw [mfderiv_comp _ ((d.hol _ (d.e.map_target hu)).mdifferentiableAt (by simp))
    ((d.inv _ hu).mdifferentiableAt (by simp))] at h
  intro v w h'
  have ht (a : Plane) := congrArg (fun L => L a) h
  exact (ht v).symm.trans ((congrArg
    (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, Plane) d.e (d.e.symm u)) h').trans (ht w))

variable [IsManifold 𝓘(ℂ, E) ω X] {Ω : Form E X}

@[expose] def length (F : Surface E X) (Ω : Form E X) (x : X) : ℝ :=
  Ω.pull d.e.symm (d.e x) (d.Z F (d.e x))

theorem length_cont (Ω : Form E X) (hx : x ∈ d.e.source) (hs : F.π x = (s:Base)) :
    ContinuousAt (d.length F Ω) x := by
  have h := d.e.continuousAt hx
  exact (Ω.pull_smooth (d.inv _ (d.e.map_source hx)) _).continuousAt.comp
    (f := fun y => (d.e y,d.Z F (d.e y))) (h.prodMk_nhds ((d.continuous_Z hx hs).comp h))

theorem length_pos (hh : Ω.Positive) (hx : x ∈ d.e.source) (h : d.Z F (d.e x) ≠ 0) :
    0 < d.length F Ω x :=
  hh _ _ (fun he => h ((d.injective (d.e.map_source hx)) (he.trans (map_zero _).symm)))

theorem length_zero (Ω : Form E X) (h : d.Z F (d.e x) = 0) : d.length F Ω x = 0 := by
  have he := Ω.pull_smul d.e.symm (d.e x) (0:Plane) 0
  simpa [length,h] using he

end Coordinate

namespace Symplectic

variable [IsManifold 𝓘(ℂ, E) ω X] (S : Symplectic E X) {C : Patch F} {Ω : Form E X}

theorem metric (Ω : Form E X) (hs : s ∈ C.U) (hx : C.p (s,z) ∈ (S.c x).e.source) :
    C.vertical Ω s z = ‖S.first C s‖^2 * (S.c x).length F Ω (C.p (s,z)) := by
  let d := S.c x
  have he := d.undo hx (C.hol _ hs _).continuousAt
  change Ω.pull C.p (s,z) Two.vert = _
  rw [Ω.pull_congr he.symm, Ω.pull_comp (d.rep hx (C.hol _ hs _))
    (d.inv _ (d.e.map_source hx)), S.vertical hs hx, Ω.pull_smul]
  rfl

theorem same_length (hs : s ∈ C.U) (h : C.Flat Ω s)
    {x y i j : X} (hx : x ∈ (S.c i).e.source) (hy : y ∈ (S.c j).e.source)
    (he : F.π x = (s:Base)) (he' : F.π y = (s:Base)) :
    (S.c i).length F Ω x = (S.c j).length F Ω y := by
  obtain ⟨z,rfl⟩ := C.onto s hs x he
  obtain ⟨w,rfl⟩ := C.onto s hs y he'
  have hh := h z w
  rw [S.metric Ω hs hx, S.metric Ω hs hy] at hh
  exact mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (S.first_ne hs))) hh

end Symplectic
end Elliptic
end ArchimedeanHeightPairing
