module

public import ArchimedeanHeightPairing.Plumbing.Normal
public import ArchimedeanHeightPairing.Plumbing.Translation
public import ArchimedeanHeightPairing.Residue.Atlas
import TauCeti.Topology.Algebra.Module.Determinant
import Mathlib.Tactic

/-!
# Normalizing the volume in regular charts and at a crossing
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis
open scoped Topology ContDiff Manifold Classical

namespace ArchimedeanHeightPairing.Plumbing
open Elliptic

variable {X : Type} [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold 𝓘(ℂ,Plane) ω X] [T2Space X]
    {F : Surface Plane X} {C : Patch F} {x y : X} {s z w a b : ℂ}
    {S : Symplectic Plane X}

open Two

variable {p : Plane → X} {u : Plane}

omit [T2Space X] in
theorem iso_of_jac (hp : ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω p u) (hn : S.jac p u ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω p u := by
  let c := S.c (p u)
  have h := c.hol _ (S.cover _)
  have hi : Function.Injective (mfderiv 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) (c.e ∘ p) u) := by
    rw [mfderiv_eq_fderiv]
    exact ((ContinuousLinearMap.isInvertible_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)).injective
  rw [mfderiv_comp _ (h.mdifferentiableAt (by simp)) (hp.mdifferentiableAt (by simp))] at hi
  obtain ⟨V,hV,ho,hx⟩ := _root_.eventually_nhds_iff.mp (holomorphic_near hp)
  refine TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv
    (s := V) (fun _ hy => (hV _ hy).contMDiffWithinAt) ho hx
    BoundarylessManifold.isInteriorPoint (by simp) ?_ rfl
  exact Function.Injective.of_comp hi

omit [T2Space X] [IsManifold 𝓘(ℂ,Plane) ω X] in
theorem jac_ne (S : Symplectic Plane X)
    (hp : IsLocalDiffeomorphAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω p u) : S.jac p u ≠ 0 :=
  S.nonzero hp.contMDiffAt hp.contMDiffAt_localInverse hp.localInverse_eventuallyEq_left

theorem plane_iso {ρ : Plane → Plane} (hρ : ContDiffAt ℂ ω ρ u) (hn : jac ρ u ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω ρ u :=
  Residue.chart (h := id) (g := id) contMDiffAt_id contMDiffAt_id EventuallyEq.rfl hρ hn

omit [T2Space X] [IsManifold 𝓘(ℂ,Plane) ω X] in
/-- Change variables only in the source, leaving the map to the base unchanged. -/
theorem reparam {B : Plane → ℂ} {A : ℂ → ℂ}
    (hp : IsLocalDiffeomorphAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω p 0)
    (hb : ∀ᶠ v in 𝓝 (0:Plane), F.π (p v) = ↑(B v))
    {ρ : Plane → Plane} (hρ : ContDiffAt ℂ ω ρ 0) (h₀ : ρ 0 = 0) (hn : jac ρ 0 ≠ 0)
    (hB : ∀ v, B (ρ v) = B v)
    (h : ∀ᶠ v in 𝓝 (0:Plane), S.jac p v = A (B v) * jac ρ v) :
    ∃ q : Plane → X, q 0 = p 0 ∧ IsLocalDiffeomorphAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω q 0 ∧
      ∀ᶠ v in 𝓝 (0:Plane), F.π (q v) = ↑(B v) ∧ S.jac q v = A (B v) := by
  have hi := plane_iso hρ hn
  let g := hi.localInverse
  have h₁ : g 0 = 0 := by simpa [g,h₀] using hi.localInverse_left_inv hi.localInverse_mem_target
  have hg : IsLocalDiffeomorphAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω g 0 := by
    simpa only [h₀] using hi.localInverse_isLocalDiffeomorphAt
  have he : ρ ∘ g =ᶠ[𝓝 (0:Plane)] id := by
    simpa only [h₀] using hi.localInverse_eventuallyEq_right
  refine ⟨p ∘ g,by simp [h₁],hg.comp 𝓘(ℂ,Plane) X (g := p) (by rw [h₁]; exact hp),?_⟩
  have ht : Tendsto g (𝓝 0) (𝓝 0) := by
    simpa only [h₁] using hg.contMDiffAt.continuousAt.tendsto
  filter_upwards [eventually_eventually_nhds.mpr he,hg.eventually,
    ht.eventually (hb.and (h.and (hp.eventually.and hi.eventually)))] with v hv hd hw
  obtain ⟨hb',hj,hp',hi'⟩ := hw
  change ρ ∘ g =ᶠ[𝓝 v] id at hv
  have e : ρ (g v) = v := hv.eq_of_nhds
  have e' : B (g v) = B v := (hB _).symm.trans (congrArg B e)
  have dg := hd.contMDiffAt.contDiffAt.differentiableAt (by simp)
  have hk := Two.congr hv
  rw [Two.chain dg (hi'.contMDiffAt.contDiffAt.differentiableAt (by simp)),
    show jac id v = 1 by rw [jac,fderiv_id,Two.det]; simp [horiz,vert]] at hk
  refine ⟨hb'.trans (congrArg _ e'),?_⟩
  rw [S.compose dg hp'.contMDiffAt,hj,e',mul_assoc,hk,mul_one]

end ArchimedeanHeightPairing.Plumbing
