module

public import ArchimedeanHeightPairing.Weierstrass.Discriminant
import Mathlib.Tactic

/-!
# Local sections through arbitrary smooth points, including the fibre at infinity
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Weierstrass

open ArchimedeanHeightPairing.Cubic Scroll Embedded WeierstrassCurve
open ArchimedeanHeightPairing.NonHolder.Core

variable {n : ℕ} {b d : Fin 2} {s t u v w : ℂ} {p e : P2}
    {x y : Raw} {A B : Triple}

open Hypersurface ArchimedeanHeightPairing.NonHolder.AppendixC.BlowupI2
variable {q : Three}


@[expose] def Submersive (n : ℕ) (b : Fin 2) (x : Raw) : Prop :=
  ∃ (f : Raw → Plane) (g : Plane → Raw),
      Germ R 𝓘(ℂ,Plane) (resolved n b) univ x f g ∧
      ((∀ y, (f y).1 = y.1) ∨ (∀ y, (f y).2 = y.1))

theorem smooth_coordinates (hx : x ∈ resolved n b) (h : Smooth (W n b x.1) x.2.1) :
    Submersive n b x := by
  obtain ⟨s,p,e⟩ := x
  change Smooth (W n b s) p at h
  rcases options h.on with rfl|⟨u,v,rfl⟩
  · have hv : Kind.valid n b .infinity (s,origin,e) := ⟨origin_middle,arrow_origin _ _ _⟩
    have hp : partialAt (Kind.eqn n b .infinity) 2 (Kind.project .infinity (s,origin,e)) ≠ 0 :=
      by simp [Kind.eqn,Kind.project,origin_vec,section_v]
    obtain ⟨g,hg⟩ := Hypersurface.graph (Kind.analytic _ _ _ _) (Kind.eqn_zero hx hv) hp
    exact ⟨_,_,(Kind.germ hx hv).trans hg,Or.inl fun _ => rfl⟩
  have hv : Kind.valid n b .ordinary (s,pair u v,e) := ⟨pair_last _ _,smooth_away h⟩
  have hp : partialAt (Kind.eqn n b .ordinary) 1 (Kind.project .ordinary (s,pair u v,e)) ≠ 0 ∨
      partialAt (Kind.eqn n b .ordinary) 2 (Kind.project .ordinary (s,pair u v,e)) ≠ 0 := by
    simpa [Kind.eqn,Kind.project,pair_vec] using vertical h
  rcases hp with hp|hp
  · obtain ⟨g,hg⟩ := Hypersurface.graph (Kind.analytic _ _ _ _) (Kind.eqn_zero hx hv) hp
    exact ⟨_,_,(Kind.germ hx hv).trans hg,Or.inr fun _ => rfl⟩
  obtain ⟨g,hg⟩ := Hypersurface.graph (Kind.analytic _ _ _ _) (Kind.eqn_zero hx hv) hp
  exact ⟨_,_,(Kind.germ hx hv).trans hg,Or.inl fun _ => rfl⟩

theorem Submersive.section (h : Submersive n b x) :
    ∃ g : ℂ → Raw, ContMDiffAt 𝓘(ℂ) R ω g x.1 ∧ g x.1 = x ∧
      ∀ᶠ s in 𝓝 x.1, g s ∈ resolved n b ∧ (g s).1 = s := by
  obtain ⟨f,g,hg,ht⟩ := h
  have hm : ∃ φ : ℂ → Plane, ContDiffAt ℂ ω φ x.1 ∧ φ x.1 = f x ∧
      ∀ t y, f y = φ t → y.1 = t := by
    rcases ht with ht|ht
    · refine ⟨fun t => (t,(f x).2),by fun_prop,Prod.ext (ht x).symm rfl,?_⟩
      exact fun _ y h => (ht y).symm.trans (congrArg Prod.fst h)
    refine ⟨fun t => ((f x).1,t),by fun_prop,Prod.ext rfl (ht x).symm,?_⟩
    exact fun _ y h => (ht y).symm.trans (congrArg Prod.snd h)
  obtain ⟨φ,hφ,hφ',hb⟩ := hm
  refine ⟨_,hg.inv.comp_of_eq hφ.contMDiffAt hφ',(congrArg g hφ').trans hg.at_center,?_⟩
  have ht' : Tendsto φ (𝓝 x.1) (𝓝 (f x)) := hφ' ▸ hφ.continuousAt.tendsto
  filter_upwards [ht'.eventually hg.right] with t hh
  exact ⟨(hh trivial).1,hb t _ (hh trivial).2⟩

open Elliptic Sphere in
theorem section_criterion {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    {π : M → Base} {a : M} {g : ℂ → M} (hπ : ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ) ω π a)
    (hg : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,Plane) ω g s) (hga : g s = a)
    (he : π ∘ g =ᶠ[𝓝 s] base b) (hb : b = 0 ∨ s = 0) :
    Function.Surjective (mfderiv 𝓘(ℂ,Plane) 𝓘(ℂ) π a) := by
  let c := chartAt ℂ (base b s)
  have hc : (c.symm : ℂ → Base) = base b := by
    by_cases h : b = 0
    · subst b; rfl
    have h₁ : b = 1 := by omega
    have h₂ := hb.resolve_left h
    subst b s
    simp only [c,base_infty,chartAt_infty]
    rfl
  have h₀ : c (base b s) = s := by
    by_cases h : b = 0
    · subst b; exact affineChart_coe s
    have h₁ : b = 1 := by omega
    have h₂ := hb.resolve_left h
    subst b s
    simp only [c,base_infty,chartAt_infty,invChart_infty]
  have hm : base b s ∈ c.source := mem_chart_source _ _
  have hd : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω c (base b s) :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hm)
  have hr : π ∘ (g ∘ c) =ᶠ[𝓝 (base b s)] id := by
    have ht : Tendsto c (𝓝 (base b s)) (𝓝 s) := by simpa only [h₀] using hd.continuousAt.tendsto
    filter_upwards [ht.eventually he,c.open_source.eventually_mem hm] with z hz hz'
    exact hz.trans (by rw [←hc,c.left_inv hz']; rfl)
  have eq : (g ∘ c) (base b s) = a := by rw [Function.comp_apply,h₀,hga]
  rw [←eq] at hπ ⊢
  have hp := hr.mfderiv_eq (I := 𝓘(ℂ)) (I' := 𝓘(ℂ))
  rw [mfderiv_comp _ (hπ.mdifferentiableAt (by simp))
      ((hg.comp_of_eq hd h₀).mdifferentiableAt (by simp)),mfderiv_id] at hp
  exact fun v => ⟨_,congrArg (fun L => L v) hp⟩

end ArchimedeanHeightPairing.Weierstrass
