module

public import ArchimedeanHeightPairing.Symplectic.Volume
import Mathlib.Tactic

/-!
# The vertical vector of the elliptic fibration

In any Darboux chart it is the rotation of the differential of the
base coordinate. In particular the Hamiltonian vector is zero at the
critical points and nowhere else, including over a critical value.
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

open Two

variable (d : Coordinate E X) (F)

@[expose] def base := ArchimedeanHeightPairing.Sphere.affineChart ∘ F.π ∘ d.e.symm
@[expose] def Z (u : Plane) := rot (fderiv ℂ (d.base F) u)

variable {F}

theorem hol_base (hx : x ∈ d.e.source) (hs : F.π x = (s:Base)) :
    ContDiffAt ℂ ω (d.base F) (d.e x) := by
  have ha : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω ArchimedeanHeightPairing.Sphere.affineChart (F.π x) := by
    rw [hs, ← ArchimedeanHeightPairing.Sphere.chartAt_coe s]
    exact contMDiffOn_chart.contMDiffAt ((chartAt ℂ (s:Base)).open_source.mem_nhds
      (mem_chart_source ℂ _))
  exact (ha.comp_of_eq ((F.hol _).comp _ (d.inv _ (d.e.map_source hx)))
    (congrArg F.π (d.e.left_inv hx))).contDiffAt

theorem continuous_Z (hx : x ∈ d.e.source) (hs : F.π x = (s:Base)) :
    ContinuousAt (d.Z F) (d.e x) := by
  have ht := ((d.hol_base hx hs).fderiv_right (m := ω) (by simp)).continuousAt
  exact (ht.clm_apply continuousAt_const).neg.prodMk_nhds (ht.clm_apply continuousAt_const)

theorem zero_iff (F : Surface E X) (v : Plane) :
    d.Z F v = 0 ↔ fderiv ℂ (d.base F) v = 0 := rot_zero

variable {C : Patch F}

theorem projection (hs : s ∈ C.U) (hx : C.p (s,z) ∈ d.e.source) :
    d.base F ∘ (d.e ∘ C.p) =ᶠ[𝓝 (s,z)] Prod.fst := by
  filter_upwards [d.undo hx (C.hol _ hs _).continuousAt,
    continuousAt_fst.eventually (C.isOpen.eventually_mem hs)] with v hv hu
  change ArchimedeanHeightPairing.Sphere.affineChart (F.π ((d.e.symm ∘ d.e ∘ C.p) v)) = v.1
  rw [hv, C.base v.1 hu v.2, ArchimedeanHeightPairing.Sphere.affineChart_coe]

theorem horizontal (hs : s ∈ C.U) (hx : C.p (s,z) ∈ d.e.source) (v : Plane) :
    fderiv ℂ (d.base F) (d.e (C.p (s,z))) (fderiv ℂ (d.e ∘ C.p) (s,z) v) = v.1 := by
  have h := (d.projection hs hx).fderiv_eq (𝕜 := ℂ)
  have hf := d.hol_base hx (C.base _ hs z)
  rw [fderiv_comp (s,z) (f := d.e ∘ C.p) (hf.differentiableAt (by simp))
    ((d.rep hx (C.hol _ hs _)).differentiableAt (by simp)),
    hasFDerivAt_fst.fderiv] at h
  exact congrArg (fun L => L v) h

theorem vertical (hs : s ∈ C.U) (hx : C.p (s,z) ∈ d.e.source) :
    fderiv ℂ (d.e ∘ C.p) (s,z) vert =
      Two.jac (d.e ∘ C.p) (s,z) • d.Z F (d.e (C.p (s,z))) :=
  contraction _ _ (d.horizontal hs hx)

theorem regular (hs : s ∈ C.U) (hx : C.p (s,z) ∈ d.e.source) :
    d.Z F (d.e (C.p (s,z))) ≠ 0 := by
  intro h
  have h' := d.horizontal hs hx horiz
  rw [(d.zero_iff _ _).mp h] at h'
  exact zero_ne_one h'

theorem slope (hs : s ∈ C.U) (hx : C.p (s,z) ∈ d.e.source) (b : ℂ) :
    HasDerivAt (fun w => d.e (C.p (s,z+b*w)))
      (b • fderiv ℂ (d.e ∘ C.p) (s,z) vert) 0 := by
  let q (w : ℂ) := (s,z+b*w)
  have hq : q 0 = (s,z) := by simp [q]
  have hd : HasDerivAt q (b • vert) 0 := by
    simpa [q, vert, Prod.smul_mk] using (hasDerivAt_const (0:ℂ) s).prodMk
      (((hasDerivAt_id' (0:ℂ)).const_mul b).const_add z)
  have hf := (d.rep hx (C.hol _ hs z)).differentiableAt (by simp)
  rw [← hq] at hf
  have h := hf.hasFDerivAt.comp_hasDerivAt 0 hd
  rw [hq, map_smul] at h
  exact h

end Coordinate
end Elliptic
end ArchimedeanHeightPairing
