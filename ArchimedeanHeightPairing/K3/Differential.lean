module

public import ArchimedeanHeightPairing.Examples.Applications
import Mathlib.Tactic

/-!
# Holomorphic differentials tested on local holomorphic parametrizations
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.K3

open Elliptic Two

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]

variable {B D : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    {p : B → X} {q : D → B} {x : X} {z : B} {w : D}


/-- A holomorphic one-form, specified by its coefficients on parametrizations.
The chain rule includes changes of chart as well as restrictions to curves. -/
structure Differential (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] where
  pull : ∀ {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B],
    (B → X) → B → B →L[ℂ] ℂ
  analytic : ∀ {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    {p : B → X} {z : B}, ContMDiffAt 𝓘(ℂ,B) 𝓘(ℂ,E) ω p z →
      ∀ v, AnalyticAt ℂ (fun a => pull p a v) z
  congr : ∀ {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    {p r : B → X} {z : B}, p =ᶠ[𝓝 z] r → pull p z = pull r z
  chain : ∀ {B D : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    {p : B → X} {q : D → B} {w : D}, ContDiffAt ℂ ω q w →
      ContMDiffAt 𝓘(ℂ,B) 𝓘(ℂ,E) ω p (q w) →
      ∀ v, pull (p ∘ q) w v = pull p (q w) (fderiv ℂ q w v)

namespace Differential

variable (A : Differential E X)

@[expose] def Vanishes (x : X) : Prop :=
  ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    {p : B → X} {z : B}, p z = x → ContMDiffAt 𝓘(ℂ,B) 𝓘(ℂ,E) ω p z → A.pull p z = 0

theorem vanish (hp : ContMDiffAt 𝓘(ℂ,B) 𝓘(ℂ,E) ω p z)
    {r : X → B} (hr : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,B) ω r (p z))
    (hz : r (p z) = z) (hi : p ∘ r =ᶠ[𝓝 (p z)] id) (h : A.pull p z = 0) :
    A.Vanishes (p z) := by
  intro D _ _ _ g a he hg
  have hh := (hr.comp_of_eq hg he).contDiffAt
  have he' : p ∘ (r ∘ g) =ᶠ[𝓝 a] g := hi.comp_tendsto (he ▸ hg.continuousAt.tendsto)
  have ha : (r ∘ g) a = z := by rw [Function.comp_apply,he,hz]
  apply ContinuousLinearMap.ext
  intro v
  rw [← A.congr he',A.chain hh (ha.symm ▸ hp),ha,h]
  rfl

theorem coordinate {d : Coordinate E X} (hx : x ∈ d.e.source)
    (h : A.pull d.e.symm (d.e x) = 0) : A.Vanishes x := by
  have hh : d.e.symm ∘ d.e =ᶠ[𝓝 x] id := by
    filter_upwards [d.e.open_source.eventually_mem hx] with y hy
    exact d.e.left_inv hy
  have e := d.e.left_inv hx
  exact e ▸ A.vanish (d.inv _ (d.e.map_source hx)) (r := d.e) (by rw [e]; exact d.hol _ hx)
    (d.e.right_inv (d.e.map_source hx)) (by rw [e]; exact hh) h

theorem continuation [PreconnectedSpace X] (S : Symplectic E X)
    (h : ∀ᶠ y in 𝓝 x, A.Vanishes y) (a : X) : A.Vanishes a := by
  let U := {y | ∀ᶠ v in 𝓝 y, A.Vanishes v}
  suffices hu : closure U ∩ univ ⊆ U from
    (show ∀ᶠ v in 𝓝 a, A.Vanishes v from
      isPreconnected_univ.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds
        ⟨x,mem_univ _,h⟩ hu (mem_univ a)).self_of_nhds
  rintro y ⟨hy,_⟩
  let d := S.c y
  have hm : y ∈ d.e.source := S.cover _
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp
    (d.e.open_target.mem_nhds (d.e.map_source hm))
  have he := (d.hol _ hm).continuousAt
  have hn : ∀ᶠ u in 𝓝 y, u ∈ d.e.source ∧ d.e u ∈ ball (d.e y) r :=
    (d.e.open_source.eventually_mem hm).and (he.eventually (ball_mem_nhds _ hr))
  obtain ⟨u,⟨hu,hb⟩,hu'⟩ := mem_closure_iff_nhds.mp hy _ hn
  change ∀ᶠ v in 𝓝 u, A.Vanishes v at hu'
  have hz (v : Plane) : (fun z => A.pull d.e.symm z v) =ᶠ[𝓝 (d.e u)] fun _ => 0 := by
    have ht : Tendsto d.e.symm (𝓝 (d.e u)) (𝓝 u) := by
      simpa only [d.e.left_inv hu] using (d.inv _ (d.e.map_source hu)).continuousAt.tendsto
    filter_upwards [ht.eventually hu',d.e.open_target.eventually_mem (d.e.map_source hu)]
      with z h₁ h₂
    rw [h₁ _ rfl (d.inv _ h₂)]
    rfl
  change ∀ᶠ a in 𝓝 y, A.Vanishes a
  filter_upwards [hn] with a ha
  apply A.coordinate (d := d) ha.1
  apply ContinuousLinearMap.ext
  intro v
  have han : AnalyticOnNhd ℂ (fun z => A.pull d.e.symm z v) (ball (d.e y) r) :=
    fun _ hw => A.analytic (d.inv _ (hr' hw)) v
  exact han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_ball
    hb (hz v) ha.2

end Differential
end ArchimedeanHeightPairing.K3
