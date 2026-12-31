module

public import ArchimedeanHeightPairing.Kodaira.Regular
import Mathlib.Tactic

/-!
# Normal crossings in the original surface and on a base disc
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Kodaira

open ArchimedeanHeightPairing.Cubic Scroll Embedded WeierstrassCurve
open ArchimedeanHeightPairing.NonHolder.Core
open Elliptic (Base)
open ArchimedeanHeightPairing.Weierstrass


open Elliptic.Two

variable {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold 𝓘(ℂ,Plane) ω X] {r : X → ℂ} {π : X → Base} {x : X}


/-- A double point of the fibre in the finite chart of the base. -/
@[expose] def Double (π : X → Base) (x : X) : Prop :=
  ∃ (f : X → Plane) (g : Plane → X) (u : X → ℂ),
    f x = 0 ∧ ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω f x ∧
    ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω g (f x) ∧ g ∘ f =ᶠ[𝓝 x] id ∧
    ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ) ω u x ∧ u x ≠ 0 ∧
    ∀ᶠ y in 𝓝 x, π y = ↑((f y).1 * (f y).2 * u y)

@[expose] def Crossing (r : X → ℂ) (x : X) : Prop :=
  ∃ d : Cross Plane r, d.centre = x ∧ d.a = 1 ∧ d.m = 1 ∧ d.n = 1

omit [IsManifold 𝓘(ℂ,Plane) ω X] in
theorem Crossing.node (h : Crossing r x) : Node Plane r x := by
  obtain ⟨d,hx,_,_,hn⟩ := h
  exact ⟨d,hx,by rw [hn]; decide⟩

omit [IsManifold 𝓘(ℂ,Plane) ω X] in
theorem crossing_of_iso {f : X → Plane}
    (hm : IsLocalDiffeomorphAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω f x)
    (h₀ : f x = 0) (hp : ∀ᶠ y in 𝓝 x, r y = (f y).1 * (f y).2) : Crossing r x := by
  let e := hm.localInverse.symm
  have he : x ∈ e.source := hm.localInverse_mem_target
  have hE : EqOn f e e.source := by
    intro a ha
    exact (congrArg f (hm.localInverse.right_inv ha).symm).trans
      (hm.localInverse_right_inv (hm.localInverse.symm.map_source ha))
  obtain ⟨V,hV,ho,hx⟩ := eventually_nhds_iff.mp hp
  let d := e.toOpenPartialHomeomorph.restrOpen V ho
  have hx' : x ∈ d.source := ⟨he,hx⟩
  have hd : d x = 0 := (hE he).symm.trans h₀
  have hz : (0 : Plane) ∈ d.target := hd ▸ d.map_source hx'
  refine ⟨⟨d,hz,?_,?_,1,1,1,one_ne_zero,by decide,?_⟩,?_,rfl,rfl,rfl⟩
  · exact fun _ hy => (e.contMDiffOn_toFun.contMDiffAt
      (e.open_source.mem_nhds hy.1)).contMDiffWithinAt
  · exact fun _ hy => (e.contMDiffOn_invFun.contMDiffAt
      (e.open_target.mem_nhds hy.1)).contMDiffWithinAt
  · intro z hz'
    have hy := d.map_target hz'
    have hf : f (d.symm z) = z := (hE hy.1).trans (d.right_inv hz')
    rw [hV _ hy.2,hf,one_mul,pow_one,pow_one]
  change d.symm 0 = x
  rw [←hd,d.left_inv hx']

theorem crossing_of_unit {f : X → Plane} {g : Plane → X} {u : X → ℂ}
    (h₀ : f x = 0) (hf : ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω f x)
    (hg : ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω g (f x)) (hi : g ∘ f =ᶠ[𝓝 x] id)
    (hu : ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ) ω u x) (hn : u x ≠ 0)
    (hp : ∀ᶠ y in 𝓝 x, r y = (f y).1 * (f y).2 * u y) : Crossing r x := by
  let ρ := fun q : Plane => (q.1 * u (g q),q.2)
  have he : g (f x) = x := hi.self_of_nhds
  have hd := (hu.comp_of_eq hg he).contDiffAt
  have hρ : ContDiffAt ℂ ω ρ (f x) := (contDiffAt_fst.mul hd).prodMk contDiffAt_snd
  have hj : jac ρ (f x) ≠ 0 := by
    have h := (hasFDerivAt_fst.mul (hd.differentiableAt (by simp)).hasFDerivAt).prodMk
      hasFDerivAt_snd
    simp only [Pi.mul_apply,Function.comp_apply] at h
    unfold ρ
    rw [jac,h.fderiv,Elliptic.Two.det]
    simpa [Function.comp_apply,horiz,vert,he,show (f x).1 = 0 by rw [h₀]; rfl] using hn
  refine crossing_of_iso (Residue.chart hf hg hi hρ hj) ?_ ?_
  · simp [ρ,h₀]
  filter_upwards [hi,hp] with y hy hy'
  change g (f y) = y at hy
  simp only [Function.comp_apply,ρ,hy,hy']
  ring

theorem unit_on_disc (c : BaseDisc (↑(0:ℂ) : Base)) :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v 0 ∧ v 0 ≠ 0 ∧ ∀ z : ℂ, c.z ↑z = z * v z := by
  let F : ℂ → ℂ := fun z => c.z ↑z
  have ha : AnalyticAt ℂ F 0 :=
    ((c.forward _ c.here).comp (0:ℂ) (Sphere.contMDiff_coe _)).contDiffAt.analyticAt
  have hd : deriv F 0 ≠ 0 := by
    apply (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero ha).mp
    refine ⟨(fun z : ℂ => (↑z : Base)) ⁻¹' c.U,
      (Sphere.contMDiff_coe (𝕜 := ℂ) _).continuousAt (c.U.isOpen.mem_nhds c.here),?_⟩
    intro z hz w hw he
    exact OnePoint.coe_injective ((c.left _ hz).symm.trans
      ((congrArg c.x he).trans (c.left _ hw)))
  have h₀ : F 0 = 0 := c.center
  refine ⟨dslope F 0,ha.dslope 0,by simpa using hd,?_⟩
  intro z
  simpa [h₀] using (sub_smul_dslope F 0 z).symm


theorem Double.crossing {F : Elliptic.Surface Plane X} [CompactSpace X]
    {c : F.Chart (↑(0:ℂ))} {y : c.region} (h : Double F.π y.val) :
    Crossing c.family.π y := by
  obtain ⟨f,g,u,h₀,hf,hg,hi,hu,hn,hp⟩ := h
  have he : g (f y.val) = y.val := hi.self_of_nhds
  have hm : ∀ᶠ z in 𝓝 (f y.val), g z ∈ c.region :=
    hg.continuousAt.eventually (c.region.isOpen.eventually_mem (he.symm ▸ y.property))
  let G : Plane → c.region := into (c.region : Set X) y ∘ g
  have hg' : ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω G (f y.val) :=
    Elliptic.Overlap.hol_subtype.mpr (hg.congr_of_eventuallyEq
      (hm.mono fun _ hz => into_val hz))
  have hi' : G ∘ f ∘ (Subtype.val : c.region → X) =ᶠ[𝓝 y] id := by
    filter_upwards [continuous_subtypeVal.continuousAt.eventually hi] with a ha
    change g (f a.val) = a.val at ha
    apply Subtype.ext
    change (into (c.region : Set X) y (g (f a.val))).val = a.val
    rw [ha,into_val a.property]
  obtain ⟨v,hv,hv₀,hv'⟩ := unit_on_disc c.toBaseDisc
  let t := fun a => (f a).1 * (f a).2 * u a
  have ht : t y.val = 0 := by simp [t,h₀]
  have ht' : ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ) ω t y.val :=
    ((contDiffAt_fst.contMDiffAt.comp _ hf).mul (contDiffAt_snd.contMDiffAt.comp _ hf)).mul hu
  have hu' := hu.mul ((hv.contDiffAt.contMDiffAt).comp_of_eq ht' ht)
  refine crossing_of_unit (f := f ∘ Subtype.val) (u := (u * (v ∘ t)) ∘ Subtype.val) h₀
    (hf.comp _ (contMDiff_subtypeVal _)) hg' hi' (hu'.comp _ (contMDiff_subtypeVal _))
    (mul_ne_zero hn (by rw [Function.comp_apply,ht]; exact hv₀)) ?_
  filter_upwards [continuous_subtypeVal.continuousAt.eventually hp] with a ha
  change c.z (F.π a.val) = (f a.val).1 * (f a.val).2 * (u a.val * v (t a.val))
  rw [ha,hv',← mul_assoc]

end ArchimedeanHeightPairing.Kodaira
