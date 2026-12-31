module

public import ArchimedeanHeightPairing.Residue.Primitive
import Mathlib.Tactic
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# Extension of a rational two-form via its regular local densities
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Residue

open MeasureTheory Elliptic Two

variable {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold 𝓘(ℂ,Plane) ω X] {x : X} {U : Set X} {A : X → Plane} {D : X → ℂ}


/-- The test maps need only meet the dense set at their marked point. -/
@[expose] def Formula (A : X → Plane) (D : X → ℂ) (h : X → Plane)
    (f : Plane → ℂ) (y : X) : Prop :=
  ∀ (p : Plane → X) (z : Plane), p z = y → ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω p z →
    jac (A ∘ p) z = D y * (f (h y) * jac (h ∘ p) z)

@[expose] def Regular (U : Set X) (A : X → Plane) (D : X → ℂ) (x : X) : Prop :=
  ∃ (h : X → Plane) (g : Plane → X) (f : Plane → ℂ),
    ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω h x ∧
    ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω g (h x) ∧ g ∘ h =ᶠ[𝓝 x] id ∧
    AnalyticAt ℂ f (h x) ∧ f (h x) ≠ 0 ∧ ∀ᶠ y in 𝓝 x, y ∈ U → Formula A D h f y

theorem chart {h : X → Plane} {g : Plane → X} {ρ : Plane → Plane}
    (hh : ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω h x)
    (hg : ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω g (h x)) (hi : g ∘ h =ᶠ[𝓝 x] id)
    (hρ : ContDiffAt ℂ ω ρ (h x)) (hj : jac ρ (h x) ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω (ρ ∘ h) x := by
  have he := hρ.contMDiffAt.comp x hh
  obtain ⟨V,hV,ho,hx⟩ := eventually_nhds_iff.mp (holomorphic_near he)
  have hv : ContMDiffOn 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω (ρ ∘ h) V :=
    fun y hy => (hV y hy).contMDiffWithinAt
  refine TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hv ho hx
    BoundarylessManifold.isInteriorPoint (by simp) ?_ rfl
  rw [mfderiv_comp _ (hρ.contMDiffAt.mdifferentiableAt (by simp))
    (hh.mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
  have hL := ((ContinuousLinearMap.isInvertible_iff_isUnit_det (fderiv ℂ ρ (h x))).mpr (isUnit_iff_ne_zero.mpr hj))
  exact hL.injective.comp (Polarization.injective_of_inverse hh hg hi)

@[expose] def Adapted (U : Set X) (A : X → Plane) (D : X → ℂ)
    (C : Coordinate Plane X) : Prop :=
  ∀ y ∈ C.e.source, y ∈ U → Formula A D C.e 1 y

theorem adapted (h : Regular U A D x) :
    ∃ C : Coordinate Plane X, x ∈ C.e.source ∧ Adapted U A D C := by
  obtain ⟨h,g,f,hh,hg,hi,hf,hn,hform⟩ := h
  obtain ⟨ρ,hρ,hj⟩ := normalize hf
  have hm := chart hh hg hi hρ (by rw [hj.self_of_nhds]; exact hn)
  let e := hm.localInverse.symm
  have he : x ∈ e.source := hm.localInverse_mem_target
  have hE : EqOn (ρ ∘ h) e e.source := by
    intro a ha
    exact (congrArg (ρ ∘ h) (hm.localInverse.right_inv ha).symm).trans
      (hm.localInverse_right_inv (hm.localInverse.symm.map_source ha))
  have hc := hh.continuousAt
  obtain ⟨V,hV,ho,hx⟩ := eventually_nhds_iff.mp ((hform.and (holomorphic_near hh)).and
    (hc.eventually (hj.and hρ.analyticAt.eventually_analyticAt)))
  let d := e.toOpenPartialHomeomorph.restrOpen V ho
  let C : Coordinate Plane X :=
    ⟨d,fun _ hy => e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds hy.1),
      fun _ hz => e.contMDiffOn_invFun.contMDiffAt (e.open_target.mem_nhds hz.1)⟩
  refine ⟨C,⟨he,hx⟩,?_⟩
  intro y hy hu p z hp hd
  obtain ⟨⟨ha,hb⟩,h₁,h₂⟩ := hV y hy.2
  have heq : C.e ∘ p =ᶠ[𝓝 z] ρ ∘ (h ∘ p) := by
    have ht : Tendsto p (𝓝 z) (𝓝 y) := hp ▸ hd.continuousAt.tendsto
    filter_upwards [ht.eventually (e.open_source.eventually_mem hy.1)] with a ha'
    exact (hE ha').symm
  rw [ha hu p z hp hd,Pi.one_apply,one_mul,Two.congr heq,
    Two.chain ((hb.comp_of_eq hd hp).contDiffAt.differentiableAt (by simp))
      (by rw [Function.comp_apply,hp]; exact h₂.differentiableAt),Function.comp_apply,hp,h₁]

omit [IsManifold 𝓘(ℂ,Plane) ω X] in
theorem transition {C B : Coordinate Plane X} (hU : Dense U) (hD : ∀ y ∈ U, D y ≠ 0)
    (hC : Adapted U A D C) (hB : Adapted U A D B) (hc : x ∈ C.e.source)
    (hb : x ∈ B.e.source) : jac (B.e ∘ C.e.symm) (C.e x) = 1 := by
  have ht := (Two.hol (C.transition B hc hb)).continuousAt.comp (C.hol x hc).continuousAt
  refine tendsto_nhds_unique_of_frequently_eq ht.tendsto (tendsto_const_nhds (x := (1:ℂ))) ?_
  have hf : ∃ᶠ y in 𝓝 x, y ∈ U := mem_closure_iff_frequently.mp (hU x)
  refine (hf.and_eventually ((C.e.open_source.eventually_mem hc).and
    (B.e.open_source.eventually_mem hb))).mono ?_
  rintro y ⟨hy,hy₁,hy₂⟩
  have hi := C.inv _ (C.e.map_source hy₁)
  have ha := hC y hy₁ hy C.e.symm _ (C.e.left_inv hy₁) hi
  have hd := hB y hy₂ hy C.e.symm _ (C.e.left_inv hy₁) hi
  have he : C.e ∘ C.e.symm =ᶠ[𝓝 (C.e y)] id := by
    filter_upwards [C.e.open_target.eventually_mem (C.e.map_source hy₁)] with z hz
    exact C.e.right_inv hz
  have hj : jac id (C.e y) = 1 := by rw [jac,fderiv_id,Two.det]; simp [horiz,vert]
  have hh := mul_left_cancel₀ (hD y hy) (hd.symm.trans ha)
  rw [Pi.one_apply,Pi.one_apply,one_mul,one_mul,Two.congr he,hj] at hh
  exact hh

theorem symplectic (hU : Dense U) (hD : ∀ y ∈ U, D y ≠ 0) (h : ∀ x, Regular U A D x) :
    Nonempty (Symplectic Plane X) := by
  choose C hC ha using fun x => adapted (h x)
  exact ⟨C,hC,fun x y _ => transition hU hD (ha x) (ha y)⟩

end ArchimedeanHeightPairing.Residue
