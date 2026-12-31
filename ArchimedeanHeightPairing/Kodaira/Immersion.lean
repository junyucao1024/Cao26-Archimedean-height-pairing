module

public import ArchimedeanHeightPairing.Kodaira.Nodes
import Mathlib.Tactic

/-!
# The parametrizations are immersions at both preimages of every node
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


variable {p : ℂ → X} {z : ℂ}

omit [IsManifold 𝓘(ℂ,Plane) ω X] in
theorem retract {k : X → ℂ} (hp : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,Plane) ω p z)
    (hk : ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ) ω k (p z))
    (hi : ∃ U ∈ 𝓝 z, InjOn (k ∘ p) U) :
    ∃ g : X → ℂ, ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ) ω g (p z) ∧ g ∘ p =ᶠ[𝓝 z] id := by
  have ha := (hk.comp z hp).contDiffAt.analyticAt
  have hd := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero ha).mp hi
  exact ⟨_,(ha.analyticAt_localInverse hd).contDiffAt.contMDiffAt.comp (p z) hk,
    ha.hasStrictDerivAt.eventually_left_inverse hd⟩

omit [IsManifold 𝓘(ℂ,Plane) ω X] in
theorem retract_branch (d : Cross Plane r) (h : p z ∈ d.e.source)
    (hp : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,Plane) ω p z) (hb : ∀ᶠ s in 𝓝 z, r (p s) = 0)
    (hi : ∃ U ∈ 𝓝 z, InjOn p U) :
    ∃ g : X → ℂ, ContMDiffAt 𝓘(ℂ,Plane) 𝓘(ℂ) ω g (p z) ∧ g ∘ p =ᶠ[𝓝 z] id := by
  obtain ⟨U,hU,hi⟩ := hi
  have hu : ∀ᶠ s in 𝓝 z, s ∈ U ∧ p s ∈ d.e.source :=
    (eventually_mem_set.mpr hU).and (hp.continuousAt.eventually (d.e.open_source.eventually_mem h))
  rcases d.analytic_branch hp h hb with h₁|h₂
  · refine retract hp (contDiffAt_snd.contMDiffAt.comp _ (d.chart h)) ⟨_,hu.and h₁,?_⟩
    exact fun _ ha _ hb he => hi ha.1.1 hb.1.1 (d.e.injOn ha.1.2 hb.1.2
      (Prod.ext (ha.2.trans hb.2.symm) he))
  refine retract hp (contDiffAt_fst.contMDiffAt.comp _ (d.chart h)) ⟨_,hu.and h₂,?_⟩
  exact fun _ ha _ hb he => hi ha.1.1 hb.1.1 (d.e.injOn ha.1.2 hb.1.2
    (Prod.ext he (ha.2.trans hb.2.symm)))

omit [IsManifold 𝓘(ℂ,Plane) ω X] in
theorem injective_mfderiv {f : Base → X} {a : Base} (d : Cross Plane r)
    (hd : f a ∈ d.e.source) (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ,Plane) ω f)
    (hb : ∀ t, r (f t) = 0) (hi : ∃ U ∈ 𝓝 a, InjOn f U) :
    Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,Plane) f a) := by
  let e := chartAt ℂ a
  have ha : a ∈ e.source := mem_chart_source _ _
  have he : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω e.symm (e a) :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source ha))
  have hx : (f ∘ e.symm) (e a) = f a := congrArg f (e.left_inv ha)
  obtain ⟨U,hU,hi⟩ := hi
  have hu : ∀ᶠ t in 𝓝 (e a), t ∈ e.target ∧ e.symm t ∈ U :=
    (e.open_target.eventually_mem (e.map_source ha)).and
      (he.continuousAt.eventually (by rw [e.left_inv ha]; exact hU))
  obtain ⟨g,hg,h⟩ := retract_branch (p := f ∘ e.symm) (z := e a) d (hx.symm ▸ hd)
    ((hf _).comp _ he) (Eventually.of_forall fun _ => hb _) ⟨_,hu,
      fun _ h₁ _ h₂ h' => e.symm.injOn h₁.1 h₂.1 (hi h₁.2 h₂.2 h')⟩
  have h₀ := h.self_of_nhds
  rw [Function.comp_apply,hx,id_eq] at h₀
  rw [hx] at hg
  refine Polarization.injective_of_inverse (hf a) (he.comp_of_eq hg h₀) ?_
  filter_upwards [e.open_source.eventually_mem ha,(e.continuousAt ha).eventually h] with t ht ht'
  simp only [Function.comp_apply,e.left_inv ht,id_eq] at ht'
  simp only [Function.comp_apply,ht',e.left_inv ht,id_eq]

end ArchimedeanHeightPairing.Kodaira
