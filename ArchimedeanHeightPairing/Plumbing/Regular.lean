module

public import ArchimedeanHeightPairing.Plumbing.Affine
import Mathlib.Tactic

/-!
# Straightening the relative differential on the regular locus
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

variable {c : F.Chart ↑(0:ℂ)} {u : c.region}

omit [T2Space X] [IsManifold 𝓘(ℂ,Plane) ω X] in
theorem affine_projection (h : F.π x = ↑s) :
    ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ) ω (Sphere.affineChart ∘ F.π) x := by
  refine ContMDiffAt.comp _ ?_ (F.hol _)
  rw [h,←Sphere.chartAt_coe]
  exact contMDiffOn_chart.contMDiffAt ((chartAt ℂ (s:Base)).open_source.mem_nhds
    (mem_chart_source ℂ _))

omit [T2Space X] in
theorem chart_regular (h : c.base u = 0) {B : Box Plane c.base 1} (hu : u ∈ B.chart.source) :
    ∃ p : Plane → X, p 0 = u.val ∧ IsLocalDiffeomorphAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω p 0 ∧
      ∀ᶠ v in 𝓝 (0:Plane), F.π (p v) = ↑v.1 := by
  let g : Plane → ℂ × Line := fun w => (c.z ↑w.1,B.coord u + toLine w.2)
  let p := B.chart.symm ∘ g
  have h₀ : g 0 = (0,B.coord u) := by simp [g,c.center]
  have hp : p 0 = u := by rw [show p 0 = B.chart.symm (g 0) from rfl,h₀]; exact B.recover hu h
  have hm : g 0 ∈ B.chart.target := by rw [h₀]; exact B.coord_mem hu h
  have hg : ContDiffAt ℂ ω g 0 := by
    have h₁ := ((c.forward _ c.here).comp (0:ℂ) (Sphere.contMDiff_coe _)).contDiffAt
    exact (h₁.comp (f := Prod.fst) (0:Plane) contDiffAt_fst).prodMk
      (contDiffAt_const.add (toLine_analytic.contDiffAt.comp _ contDiffAt_snd))
  have hd : ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω p 0 :=
    (B.backward.contMDiffAt (B.chart.open_target.mem_nhds hm)).comp _ hg.contMDiffAt
  have he : ∀ᶠ v in 𝓝 (0:Plane), g v ∈ B.chart.target ∧ F.π (p v).val = ↑v.1 := by
    have ht : ContinuousAt (fun v : Plane => (↑v.1 : Base)) 0 := by fun_prop
    filter_upwards [hg.continuousAt.eventually (B.chart.open_target.eventually_mem hm),
      ht.eventually (c.U.isOpen.eventually_mem c.here)] with v hv hv'
    exact ⟨hv,base_eq hv' (B.point_level hv)⟩
  let q := fun y : c.region => (Sphere.affineChart (F.π y.val),toLine.symm (B.coord y - B.coord u))
  have hq : ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω q (p 0) := by
    have h₁ := (affine_projection he.self_of_nhds.2).comp (p 0)
      (contMDiff_subtypeVal (I := 𝓘(ℂ,Plane)) _)
    have h₂ : ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ) ω (fun y => toLine.symm (B.coord y - B.coord u)) (p 0) :=
      toLine.symm.contDiff.contDiffAt.contMDiffAt.comp (f := fun y => B.coord y - B.coord u) (p 0)
        ((B.analytic_coord (by rw [hp]; exact hu)).sub contMDiffAt_const)
    exact h₁.prodMk_space h₂
  have hi : q ∘ p =ᶠ[𝓝 (0:Plane)] id := by
    filter_upwards [he] with v hv
    have hB : B.chart (p v) = g v := B.chart.right_inv hv.1
    simp only [Function.comp_apply,q,hv.2,Sphere.affineChart_coe,Box.coord,hB,id_eq]
    simp [g,Box.coord]
  exact ⟨Subtype.val ∘ p,congrArg Subtype.val hp,include_iso (c := c) (regular_iso hd hq hi),
    he.mono fun _ hv => hv.2⟩

structure FlatBox (S : Symplectic Plane X) (F : Surface Plane X) (x : X) where
  p : Plane → X
  r : ℝ
  pos : 0 < r
  center : p 0 = x
  iso : IsLocalDiffeomorphAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω p 0
  hol : ∀ v ∈ ball (0:Plane) r, ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ,Plane) ω p v
  base : ∀ v ∈ ball (0:Plane) r, F.π (p v) = ↑v.1
  volume : ∀ v ∈ ball (0:Plane) r, S.jac p v = 1

omit [T2Space X] in
theorem flatBox (S : Symplectic Plane X) (h : c.base u = 0) {B : Box Plane c.base 1}
    (hu : u ∈ B.chart.source) : Nonempty (FlatBox S F u.val) := by
  obtain ⟨p,hp,hi,hb⟩ := chart_regular h hu
  let ρ := fun v : Plane => (v.1,Residue.primitive 0 (S.jac p) v)
  have hf := S.analytic hi.contMDiffAt
  have hρ : ContDiffAt ℂ ω ρ 0 := contDiffAt_fst.prodMk (Residue.analytic_primitive hf).contDiffAt
  have hj : ∀ᶠ v in 𝓝 (0:Plane), Elliptic.Two.jac ρ v = S.jac p v := by
    filter_upwards [(Residue.analytic_primitive hf).eventually_analyticAt,
      Residue.derivative_primitive hf] with v hv hd
    exact (vertical hv).trans hd.deriv
  obtain ⟨q,hq,hq',he⟩ := reparam (A := fun _ => 1) (B := Prod.fst) (S := S) hi hb hρ
    (by simp [ρ,Residue.primitive]) (hj.self_of_nhds.trans_ne (jac_ne S hi))
    (fun _ => rfl) (hj.mono fun _ ht => by rw [one_mul,ht])
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp ((holomorphic_near hq'.contMDiffAt).and he)
  exact ⟨q,r,hr,hq.trans hp,hq',fun _ hv => (hr' hv).1,fun _ hv => (hr' hv).2.1,
    fun _ hv => (hr' hv).2.2⟩

end ArchimedeanHeightPairing.Plumbing
