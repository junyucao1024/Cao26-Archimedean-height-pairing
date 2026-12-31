module

public import ArchimedeanHeightPairing.Vertical.Chern
import Mathlib.Tactic

/-!
# Independence of the logarithmic metric

The difference of the smooth weights extends the difference of the
logarithms. Its restriction to each compact normalized component is a
global smooth function. The change of degree vanishes by Stokes.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {π : Y → ℂ} {x : Y}
namespace Branches

variable {A : Branches B π} {i : level π 0} {b : A.Index → ℝ} {H q : Y → ℝ} {G : DiscForm Y}


theorem same_extension (A : Branches B π) {x : Y} (hx : π x = 0)
    {f g : Y → ℝ} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (he : ∀ᶠ y in 𝓝 x, π y ≠ 0 → f y = g y) : f x = g x := by
  let c := A.chart x hx
  have ht : Tendsto (fun w : ℂ => (w, w)) (𝓝[≠] 0) (𝓝 (0 : Plane)) :=
    (continuous_id.prodMk continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hh : Tendsto (fun w => c.e.symm (w, w)) (𝓝[≠] 0) (𝓝 x) := by
    have e : c.e.symm 0 = x := A.centre _ _
    exact ((c.param c.zero).continuousAt.tendsto.comp ht).trans_eq (congrArg _ e)
  apply tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.comp hh) (hg.tendsto.comp hh)
  filter_upwards [hh.eventually he, ht.eventually c.target, self_mem_nhdsWithin] with w hw hm hn
  apply hw
  rw [c.formula _ hm]
  exact mul_ne_zero (mul_ne_zero c.unit (pow_ne_zero _ hn)) (pow_ne_zero _ hn)

theorem extend_smooth (A : Branches B π) {u : level π 0 → Y → ℝ}
    (hu : ∀ i, SmoothNear B (u i) i.val)
    (he : ∀ i, ∀ᶠ y in 𝓝 i.val, π y ≠ 0 → u i y = H y) :
    ∃ f : Y → ℝ, ∀ i : level π 0, f =ᶠ[𝓝 i.val] u i := by
  classical
  let f := fun y => if hy : π y = 0 then u ⟨y, hy⟩ y else H y
  refine ⟨f, fun i => ?_⟩
  filter_upwards [(hu i).nearby, eventually_eventually_nhds.mpr (he i)] with y hy hh
  unfold f
  split
  next h =>
    refine same_extension A h (hu ⟨y, h⟩).self.continuousAt hy.self.continuousAt ?_
    filter_upwards [he ⟨y, h⟩, hh] with w hw hw' hn
    exact (hw hn).trans (hw' hn).symm
  next h => exact (hh.self_of_nhds h).symm

theorem dd_sub {f g : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    minusDDC (f - g) z 1 = minusDDC f z 1 - minusDDC g z 1 := by
  have he := minusDDC_add (hf.sub hg) hg
  simpa only [sub_add_cancel] using! (eq_sub_iff_add_eq.mpr he.symm :
    minusDDC (fun w => f w - g w) z 1 =
      minusDDC (fun w => f w - g w + g w) z 1 - minusDDC g z 1)

variable [T2Space Y] [IsManifold 𝓘(ℂ, B) ω Y]

theorem LogMetric.independent {K : Y → ℝ} {F : DiscForm Y}
    (h : A.LogMetric b H G) (h' : A.LogMetric b K F) : A.deg G = A.deg F := by
  choose u hu su using h.chart
  choose v hv sv using h'.chart
  obtain ⟨f, hf⟩ := A.extend_smooth (u := fun i => u i - v i) (H := H - K)
    (fun i => (hu i).smooth.sub (hv i).smooth) (by
      intro i
      filter_upwards [(hu i).formula, (hv i).formula] with y hy hy' hn
      rw [Pi.sub_apply, Pi.sub_apply, hy hn, hy' hn, add_sub_add_right_eq_sub])
  have hs (y : Y) (hy : π y = 0) : SmoothNear B f y :=
    ((hu ⟨y, hy⟩).smooth.sub (hv ⟨y, hy⟩).smooth).congr (hf ⟨y, hy⟩).symm
  have he (z : A.Point) : (G - F - DiscForm.dd f) z.cross.left 0 = 0 := by
    let i : level π 0 := ⟨z.val, z.central⟩
    have hz : z.cross.left 0 = i.val := z.centre
    have ha := z.cross.left_hol z.cross.zero
    have h₁ := ((hu i).smooth.self.comp_of_eq (hol_smooth ha) hz).contDiffAt
    have h₂ := ((hv i).smooth.self.comp_of_eq (hol_smooth ha) hz).contDiffAt
    have hh : f ∘ z.cross.left =ᶠ[𝓝 0] (u i ∘ z.cross.left) - (v i ∘ z.cross.left) :=
      (show Tendsto z.cross.left (𝓝 0) (𝓝 i.val) by rw [← hz]; exact ha.continuousAt.tendsto).eventually (hf i)
    simp only [Pi.sub_apply, (su i).self_of_nhds z.cross.left 0 hz ha, (sv i).self_of_nhds z.cross.left 0 hz ha,
      DiscForm.dd, minusDDC_congr hh, dd_sub h₁ h₂, sub_self]
  have ha := fun y (_ : π y = 0) => (h.smooth y).toRegularAt
  have hb := fun y (_ : π y = 0) => (h'.smooth y).toRegularAt
  have hc := fun y (hy : π y = 0) => (DiscForm.dd_smooth (hs y hy)).toRegularAt
  have hd := fun y (hy : π y = 0) => (ha y hy).sub (hb y hy)
  have h0 := TangentialZero.deg (A := A) (F := G - F - DiscForm.dd f) he
    (fun y hy => (hd y hy).sub (hc y hy))
  rw [A.deg_sub hd hc, A.deg_sub ha hb, sub_eq_zero] at h0
  apply sub_eq_zero.mp
  rw [h0]
  funext j
  have hj : Smooth 1 (f ∘ A.loc j) :=
    fun z => (hs _ (loc_central z)).self.comp z (hol_smooth (loc_hol j z))
  change Curve.degree (A.metric j) (DiscForm.dd (f ∘ A.loc j)) = 0
  exact Curve.degree_dd (A.metric j) hj

end Branches
end ArchimedeanHeightPairing
