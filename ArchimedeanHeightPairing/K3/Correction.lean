module

public import ArchimedeanHeightPairing.K3.Gluing
import Mathlib.Tactic

/-!
# Reduction of the additive Cousin problem to pluriharmonic local splittings
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.K3

open Complex ContinuousAlternatingMap Elliptic.Two
open ArchimedeanHeightPairing.FibreAnalysis.Fibre

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℂ,V) ω M]
    {x y : M} {z : V} {G : M → M → ℂ}


/-- A local function with zero complex Hessian, expressed in the chart at x. -/
@[expose] def Pluri (f : M → ℝ) (x : M) : Prop :=
  ∀ᶠ w in 𝓝 (chartAt V x x), ddbar (f ∘ (chartAt V x).symm) w = 0

theorem pluri_of_global {f g : M → ℝ} (hg : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ) ∞ g)
    (he : g =ᶠ[𝓝 x] f) (hz : ∀ᶠ y in 𝓝 x, mddbar 2 g y = 0) : Pluri f x := by
  let e := extChartAt 𝓘(ℝ,V) x
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    have h := (continuousAt_extChartAt_symm'' (I := 𝓘(ℝ,V)) (mem_extChartAt_target x)).tendsto
    rwa [(extChartAt 𝓘(ℝ,V) x).left_inv (mem_extChartAt_source x)] at h
  have he' : g ∘ e.symm =ᶠ[𝓝 (e x)] f ∘ e.symm := he.comp_tendsto ht
  change ∀ᶠ w in 𝓝 (e x), ddbar (f ∘ e.symm) w = 0
  filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ,V)) x,ht.eventually hz,
    he'.eventuallyEq_nhds] with w hw hw' hw''
  rw [← ddbar_congr hw'',← chartRep_mddbar hg x hw]
  change ((mddbar 2 g) (e.symm w)).compContinuousLinearMap _ = 0
  rw [hw']
  ext
  rfl

namespace Compatible

variable (h : Compatible G)
include h

omit [IsManifold 𝓘(ℂ,V) ω M] in
theorem rotate : Compatible (fun x y => -I * G x y) := by
  intro x
  filter_upwards [h x] with y hy
  constructor
  · exact (show ContDiffAt ℝ ∞ (fun z : ℂ => -I*z) (G x y) by
      fun_prop).contMDiffAt.comp y hy.1
  have he : (fun z => -I * G y z) - (fun z => -I * G x z) = fun z =>
      -I * (G y - G x) z := funext fun z => (mul_sub _ _ _).symm
  rw [he]
  exact contMDiffAt_const.mul hy.2

omit [IsManifold 𝓘(ℂ,V) ω M] in
theorem sub_global {u : M → ℂ} (hu : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℂ) ∞ u) :
    Compatible (fun x => G x - u) := by
  intro x
  filter_upwards [h x] with y hy
  exact ⟨hy.1.sub (hu _),by rw [sub_sub_sub_cancel_right]; exact hy.2⟩

variable [T2Space M] [CompactSpace M]

theorem local_potential (x : M) :
    ∃ p : M → ℝ, ContMDiff 𝓘(ℝ,V) 𝓘(ℝ) ∞ p ∧ p =ᶠ[𝓝 x] re ∘ G x ∧
      (field G).extDeriv =ᶠ[𝓝 x] mddbar 2 p := by
  have hs : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ) ∞ (re ∘ G x) y :=
    (h x).mono fun y hy => reCLM.contDiff.contDiffAt.contMDiffAt.comp y hy.1
  obtain ⟨p,hp,he⟩ := extend_smooth_germ hs
  exact ⟨p,hp,he,(h.derivative x).trans
    (he.symm.eventuallyEq_nhds.mono fun _ ha => mddbar_congr ha)⟩

theorem solve_real (ω₀ : KahlerForm 2 M) :
    ∃ f : M → ℝ, ContMDiff 𝓘(ℝ,V) 𝓘(ℝ) ∞ f ∧ ∀ x, Pluri (re ∘ G x - f) x := by
  have hl : LocallyPotential (field G).extDeriv := by
    intro x
    obtain ⟨p,hp,_,he⟩ := h.local_potential x
    exact ⟨p,hp,he⟩
  have ho : (field G).extDeriv.IsOneOne := by
    intro x
    obtain ⟨p,hp,he⟩ := hl x
    rw [he.self_of_nhds]
    exact isOneOne_mddbar hp x
  obtain ⟨f,hf,he⟩ := ω₀.satisfiesDDBarLemma_of_compact _ hl.smooth ho
    ⟨field G,h.global_smooth,rfl⟩
  refine ⟨f,hf,fun x => ?_⟩
  obtain ⟨p,hp,ha,hb⟩ := h.local_potential x
  apply pluri_of_global (g := p - f) (hp.sub hf) (ha.sub (EventuallyEq.refl _ _))
  rw [mddbar_sub hp hf,← he]
  filter_upwards [hb] with y hy
  exact sub_eq_zero.mpr hy.symm

theorem correct (ω₀ : KahlerForm 2 M) :
    ∃ u : M → ℂ, ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℂ) ∞ u ∧
      ∀ x, Pluri (re ∘ (G x - u)) x ∧ Pluri (im ∘ (G x - u)) x := by
  obtain ⟨a,ha,h₁⟩ := h.solve_real ω₀
  obtain ⟨b,hb,h₂⟩ := h.rotate.solve_real ω₀
  let f := fun p : ℝ × ℝ => (p.1:ℂ) + I * p.2
  have hf : ContDiff ℝ ∞ f := (ofRealCLM.contDiff.comp contDiff_fst).add
    (contDiff_const.mul (ofRealCLM.contDiff.comp contDiff_snd))
  let u := fun y => f (a y,b y)
  refine ⟨u,fun y => hf.contDiffAt.contMDiffAt.comp y ((ha y).prodMk_space (hb y)),fun x => ?_⟩
  have hr : re ∘ (G x - u) = re ∘ G x - a := by ext; simp [u,f]
  have hi : im ∘ (G x - u) = re ∘ (fun y => -I * G x y) - b := by ext; simp [u,f]
  rw [hr,hi]
  exact ⟨h₁ x,h₂ x⟩

end Compatible
end ArchimedeanHeightPairing.K3
