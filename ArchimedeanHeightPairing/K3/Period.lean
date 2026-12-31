module

public import ArchimedeanHeightPairing.K3.Differential
import Mathlib.Tactic

/-!
# Variation of the periods forces a holomorphic differential to be horizontal
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.K3

open Elliptic Two

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]

variable {F : Surface E X} {C : Patch F} {s z w : ℂ}

namespace Differential
variable (A : Differential E X)


/-- An entire function with constant additive jumps on the lattice and
zero jump on the first generator is constant. -/
theorem quasi_periodic {f : ℂ → ℂ} (hs : s ∈ C.U) (hf : Differentiable ℂ f)
    (he : ∀ m n : ℤ, ∃ a : ℂ, ∀ z, f (z + (m + n*C.τ s)) + a = f z)
    (h₁ : f 1 = f 0) (z : ℂ) : f z = f 0 := by
  have hd : Differentiable ℂ (deriv f) := hf.deriv
  have hp (u v : ℂ) (h : C.fibre s u = C.fibre s v) : deriv f u = deriv f v := by
    obtain ⟨m,n,hm⟩ := (C.periods s hs u v).mp h
    obtain ⟨a,ha⟩ := he m n
    let t := (m:ℂ) + n * C.τ s
    have hv : v + t = u := by rw [add_comm]; exact (sub_eq_iff_eq_add.mp hm).symm
    have h' := (((hf (v+t)).hasDerivAt.comp v ((hasDerivAt_id' v).add_const t)).add_const a)
    have h'' : (fun z => f (z + t) + a) = f := funext ha
    rw [← h''] at hf
    have heq := h'.unique (hf v).hasDerivAt
    rwa [h'',hv,mul_one] at heq
  obtain ⟨a,ha⟩ := hd.exists_const_forall_eq_of_bounded (C.bounded hs hd.continuous hp)
  let g := fun w => f w - a*w
  have hg (w : ℂ) : HasDerivAt g 0 w := by
    have h := (hf w).hasDerivAt.sub ((hasDerivAt_id' w).const_mul a)
    rw [ha,mul_one,sub_self] at h
    exact h
  have h (w : ℂ) := is_const_of_deriv_eq_zero (fun y => (hg y).differentiableAt)
    (fun y => (hg y).deriv) w 0
  have hz := h 1
  simp [g,h₁] at hz
  simpa [g,hz] using h z

theorem deck (hs : s ∈ C.U) (m n : ℤ) (z : ℂ) (v : Plane) :
    A.pull C.p (s,z + (m + n * C.τ s)) (Curvature.tilt (n * deriv C.τ s) v) =
      A.pull C.p (s,z) v := by
  let t := fun x => m + n * C.τ x
  have ht : AnalyticAt ℂ t s := analyticAt_const.add (analyticAt_const.mul (C.analytic _ hs))
  have he : C.p ∘ Symplectic.shift t =ᶠ[𝓝 (s,z)] C.p := by
    filter_upwards [continuousAt_fst.tendsto.eventually (C.isOpen.eventually_mem hs)]
      with a ha
    exact (C.periods _ ha _ _).mpr ⟨m,n,by simp [t]⟩
  have hd : deriv t s = n * deriv C.τ s :=
    ((((C.analytic _ hs).differentiableAt.hasDerivAt).const_mul (n:ℂ)).const_add (m:ℂ)).deriv
  rw [← A.congr he,A.chain (SemiFlat.shift_hol (p := (s,z)) ht) (C.hol _ hs _),
    SemiFlat.shift_der (p := (s,z)) ht,show (s,z).1 = s from rfl,hd]
  rfl

theorem entire (hs : s ∈ C.U) (v : Plane) :
    Differentiable ℂ (fun z => A.pull C.p (s,z) v) := fun z =>
  ((A.analytic (C.hol _ hs z) v).comp (f := fun w => (s,w))
    (analyticAt_const.prod analyticAt_id)).differentiableAt

theorem vertical (hs : s ∈ C.U) (z : ℂ) :
    A.pull C.p (s,z) vert = A.pull C.p (s,0) vert := by
  let f := fun w => A.pull C.p (s,w) vert
  have hf : Differentiable ℂ f := A.entire hs vert
  have hp (u v : ℂ) (h : C.fibre s u = C.fibre s v) : f u = f v := by
    obtain ⟨m,n,hm⟩ := (C.periods s hs u v).mp h
    simpa only [← hm,add_sub_cancel,Curvature.tilt_vert] using A.deck hs m n v vert
  exact hf.apply_eq_apply_of_bounded (C.bounded hs hf.continuous hp) z 0

theorem jump (hs : s ∈ C.U) (m n : ℤ) (z : ℂ) :
    A.pull C.p (s,z + (m + n * C.τ s)) horiz +
      (n * deriv C.τ s) * A.pull C.p (s,0) vert = A.pull C.p (s,z) horiz := by
  have h := A.deck hs m n z horiz
  have he (a : ℂ) : Curvature.tilt a horiz = horiz + a • vert := by
    simp [Curvature.tilt,horiz,vert,Prod.mk_add_mk,Prod.smul_mk]
  rw [he,map_add,map_smul,A.vertical hs] at h
  exact h

theorem horizontal (hs : s ∈ C.U) (z : ℂ) :
    A.pull C.p (s,z) horiz = A.pull C.p (s,0) horiz :=
  quasi_periodic hs (A.entire hs horiz) (fun m n => ⟨_,A.jump hs m n⟩)
    (by simpa using A.jump hs 1 0 0) z

theorem variation (hs : s ∈ C.U) (hd : deriv C.τ s ≠ 0) (z : ℂ) :
    A.pull C.p (s,z) vert = 0 := by
  have h := A.jump hs 0 1 0
  rw [A.horizontal hs,add_eq_left,Int.cast_one,one_mul] at h
  rw [A.vertical hs]
  exact (mul_eq_zero.mp h).resolve_left hd

end Differential
end ArchimedeanHeightPairing.K3
