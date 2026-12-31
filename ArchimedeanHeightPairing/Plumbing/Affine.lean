module

public import ArchimedeanHeightPairing.Plumbing.Neck
public import ArchimedeanHeightPairing.Kodaira.TypeI
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import Mathlib.Tactic

/-!
# Passage from any base disc to the given affine parameter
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

variable [CompactSpace X] {c : F.Chart ↑(0:ℂ)} {u : c.region}

omit [T2Space X] [CompactSpace X] in
theorem regular_iso {p : Plane → X} {q : X → Plane}
    (hp : ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω p 0)
    (hq : ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω q (p 0))
    (he : q ∘ p =ᶠ[𝓝 (0:Plane)] id) :
    IsLocalDiffeomorphAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω p 0 := by
  obtain ⟨V,hV,ho,hx⟩ := _root_.eventually_nhds_iff.mp (holomorphic_near hp)
  exact TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv
    (s := V) (fun _ hy => (hV _ hy).contMDiffWithinAt) ho hx
    BoundarylessManifold.isInteriorPoint (by simp) (Polarization.injective_of_inverse hp hq he) rfl

omit [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ,Plane) ω X] in
theorem include_iso {p : Plane → c.region}
    (hp : IsLocalDiffeomorphAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω p 0) :
    IsLocalDiffeomorphAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω (Subtype.val ∘ p) 0 :=
  hp.comp 𝓘(ℂ,Plane) X (TauCeti.isLocalDiffeomorph_subtype_val _)

omit [T2Space X] [CompactSpace X] [IsManifold 𝓘(ℂ,Plane) ω X] in
theorem base_eq {z : ℂ} (hz : (z : Base) ∈ c.U) (h : c.base u = c.z ↑z) :
    F.π u.val = ↑z := (c.fibre u).symm.trans ((congrArg c.x h).trans (c.left _ hz))

open Elliptic.Two

omit [T2Space X] [CompactSpace X] in
theorem crossing_neck (S : Symplectic Plane X) (h : Kodaira.Crossing c.base u) :
    Nonempty (Neck S F u.val) := by
  obtain ⟨d,rfl,ha,hm,hn⟩ := h
  obtain ⟨v,hv,hvn,he⟩ := Kodaira.unit_on_disc c.toBaseDisc
  let B := fun w : Plane => w.1 * w.2
  let ρ := fun w : Plane => (w.1,w.2 * v (B w))
  have hb : ContDiffAt ℂ ω B 0 := by unfold B; fun_prop
  have hk : B 0 = 0 := by simp [B]
  have hd : ContDiffAt ℂ ω (v ∘ B) 0 := (hv.comp_of_eq hb.analyticAt hk).contDiffAt
  have hρ : ContDiffAt ℂ ω ρ 0 := contDiffAt_fst.prodMk (contDiffAt_snd.mul hd)
  have h₀ : ρ 0 = 0 := by simp [ρ]
  have hj : jac ρ 0 ≠ 0 := by
    have h' := hasFDerivAt_fst.prodMk
      (hasFDerivAt_snd.mul (hd.differentiableAt (by simp)).hasFDerivAt)
    simp only [Pi.mul_apply,Function.comp_apply] at h'
    unfold ρ
    rw [jac,h'.fderiv,Two.det]
    simpa [horiz,vert,hk] using hvn
  have h₁ := regular_iso (d.param d.zero) (d.chart d.mem) (d.germ_symm d.zero)
  have h₂ := (plane_iso hρ hj).comp 𝓘(ℂ,Plane) c.region (g := d.e.symm)
    (by rw [h₀]; exact h₁)
  have h₃ := include_iso (c := c) h₂
  have hmap : ∀ᶠ w in 𝓝 (0:Plane),
      F.π ((Subtype.val ∘ d.e.symm ∘ ρ) w) = ↑(w.1*w.2) := by
    have hU := (OnePoint.continuous_coe.continuousAt.comp hb.continuousAt).eventually
      (c.U.isOpen.eventually_mem (by rw [Function.comp_apply,hk]; exact c.here))
    filter_upwards [hρ.continuousAt.eventually
      (d.e.open_target.eventually_mem (by rw [h₀]; exact d.zero)),hU] with w hw ht
    apply base_eq (c := c) (u := d.e.symm (ρ w)) ht
    rw [d.formula _ hw,ha,hm,hn,he]
    simp [ρ,B,mul_assoc]
  have hc := Neck.exists_of_chart S h₃ hmap
  simpa only [Function.comp_apply,h₀] using! hc

end ArchimedeanHeightPairing.Plumbing
