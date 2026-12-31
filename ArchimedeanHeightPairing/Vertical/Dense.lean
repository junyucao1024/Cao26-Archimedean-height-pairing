module

public import ArchimedeanHeightPairing.Vertical.Intersection
import Mathlib.Tactic

/-!
# Filling in an identity of smooth forms

Change the base point of a first jet by translating a parameterized
disc. The translated disc need only meet the complement at its centre.
This proves equality on the divisor, even for directions tangent to it.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {π : Y → ℂ} {x : Y}
namespace DiscForm

variable {F G : DiscForm Y}

@[expose] def Agrees (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [ChartedSpace B Y] (F G : DiscForm Y) (x : Y) : Prop :=
  ∀ (u : ℂ → Y) (z : ℂ), u z = x → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, B) ω u z → F u z = G u z

theorem zero_at_centre (c : Cross B π) (hf : SmoothAt B F c.centre)
    (he : ∀ᶠ y in 𝓝 c.centre, π y ≠ 0 → Agrees B F 0 y) :
    Agrees B F 0 c.centre := by
  intro u z e hu
  obtain ⟨J, hj, hj'⟩ := hf.plane rfl (c.param c.zero)
  let v := c.e ∘ u
  have hv : ContDiffAt ℂ ω v z := ((c.chart c.mem).comp_of_eq hu e).contDiffAt
  have hv0 : v z = 0 := (congrArg c.e e).trans c.at_centre
  have hg : u =ᶠ[𝓝 z] c.e.symm ∘ v :=
    (hu.continuousAt.eventually (e.symm ▸ c.source)).mono fun _ h => (c.e.left_inv h).symm
  rw [hf.congr e hg, hj'.self_of_nhds _ z hv0 hv]
  let d := fderiv ℂ v z 1
  let l := 𝓝[≠] (0 : ℂ)
  have ht : Tendsto (fun w : ℂ => (w, w)) l (𝓝 (0 : Plane)) :=
    (continuous_id.prodMk continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hJ : Tendsto (fun w : ℂ => J ((w, w), d)) l (𝓝 (J (0, d))) :=
    (hj d).continuousAt.tendsto.comp (ht.prodMk_nhds tendsto_const_nhds)
  apply tendsto_nhds_unique_of_eventuallyEq hJ (tendsto_const_nhds (x := (0 : ℝ)))
  have hπ : Tendsto c.e.symm (𝓝 0) (𝓝 c.centre) := (c.param c.zero).continuousAt.tendsto
  filter_upwards [ht.eventually hj', ht.eventually c.target, (hπ.comp ht).eventually he,
    self_mem_nhdsWithin] with w hw hm he' hn
  let g := fun a => v a + (w, w)
  have h0 : g z = (w, w) := by simp [g, hv0]
  have ha : ContDiffAt ℂ ω g z := hv.add contDiffAt_const
  have hd : fderiv ℂ g z 1 = d := by simp [g, d]
  have hn' : π (c.e.symm (w, w)) ≠ 0 := by
    rw [c.formula _ hm]
    exact mul_ne_zero (mul_ne_zero c.unit (pow_ne_zero _ hn)) (pow_ne_zero _ hn)
  have hh := he' hn' _ z (congrArg c.e.symm h0)
    ((c.param hm).comp_of_eq ha.contMDiffAt h0)
  change J ((w, w), d) = 0
  rw [← hd, ← hw g z h0 ha]
  exact hh

theorem agree_near (A : Branches B π)
    (hf : ∀ᶠ y in 𝓝 x, SmoothAt B F y) (hg : ∀ᶠ y in 𝓝 x, SmoothAt B G y)
    (he : ∀ᶠ y in 𝓝 x, π y ≠ 0 → Agrees B F G y) :
    ∀ᶠ y in 𝓝 x, Agrees B F G y := by
  filter_upwards [hf, hg, eventually_eventually_nhds.mpr he] with y hy hy' he'
  by_cases hn : π y = 0
  · have ha : Agrees B (F - G) 0 y := by
      rw [← A.centre y hn]
      refine zero_at_centre _ ?_ ?_
      · rw [A.centre]
        exact hy.sub hy'
      rw [A.centre]
      filter_upwards [he'] with w hw h u z e hu
      exact sub_eq_zero.mpr (hw h u z e hu)
    exact fun u z e hu => sub_eq_zero.mp (ha u z e hu)
  exact he'.self_of_nhds hn

end DiscForm
end ArchimedeanHeightPairing
