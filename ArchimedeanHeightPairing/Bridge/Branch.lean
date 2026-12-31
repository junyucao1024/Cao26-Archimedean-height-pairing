module

public import ArchimedeanHeightPairing.Bridge.Gluing
import Mathlib.Tactic

/-!
# Restriction of the leading coefficient to a branch

The leading smooth term agrees with the prescribed function up to
an additive constant on either branch. This gives the same equation
for the curvature on both sides of a node.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {π : Y → ℂ} {x : Y}

namespace Branches

variable {A : Branches B π} {v : A.Point → ℝ} {i : level π 0} {H p q : Y → ℝ}

theorem param_nhds {z : A.Point} {P : A.Point → Prop}
    (h : ∀ᶠ w in 𝓝 (0 : ℂ), P (z.param w)) : ∀ᶠ y in 𝓝 z, P y := by
  have hc : Tendsto z.coord (𝓝 z) (𝓝 0) := by
    simpa only [z.coord_self] using (z.coord_cont z.patch_mem).tendsto
  filter_upwards [hc.eventually h, z.patch_open.eventually_mem z.patch_mem] with y hy hy'
  rwa [(z.patch_coord hy').2] at hy

namespace Presentation

theorem restriction (h : A.Presentation v i H p q) (z : A.Point) (hz : z.val = i.val) :
    ∃ d : ℝ, ∀ᶠ y in 𝓝 z, p y.val + d = v y := by
  refine A.over_point i.property (P := fun t => ∃ d : ℝ, ∀ᶠ y in 𝓝 t, p y.val + d = v y)
    ?_ ?_ z hz
  · refine ⟨0, param_nhds ?_⟩
    filter_upwards [h.left, (A.primary i).domain_open.eventually_mem (A.primary i).zero]
      with w hw hw'
    exact (add_zero _).trans ((congrArg p ((A.primary i).param_val hw')).trans hw)
  · intro hn
    have he : A.second i.val i.property hn = A.alternate i := by
      rw [alternate, dite_eq_left (show (A.atCentre i).n ≠ 0 from hn)]
    rw [he]
    refine ⟨A.jump v i, param_nhds ?_⟩
    filter_upwards [h.right hn, (A.alternate i).domain_open.eventually_mem (A.alternate i).zero]
      with w hw hw'
    rw [Point.param_val _ hw', A.alternate_cross i hn]
    exact hw

theorem equation_near (h : A.Presentation v i H p q) (hv : Smooth 1 v) :
    ∀ᶠ y in 𝓝 i.val, ∀ z : A.Point, z.val = y →
      DiscForm.dd p z.cross.left 0 = minusDDC (v ∘ z.param) 0 1 := by
  apply A.over_near i.property
  intro z hz
  obtain ⟨d, hd⟩ := h.restriction z hz
  filter_upwards [eventually_eventually_nhds.mpr hd] with t ht
  have he : p ∘ t.cross.left =ᶠ[𝓝 (0 : ℂ)] (fun w => -d + 1 * (v ∘ t.param) w) := by
    have hc : Tendsto t.param (𝓝 0) (𝓝 t) := by
      simpa only [Point.param_zero] using (t.param_cont t.zero).tendsto
    filter_upwards [hc.eventually ht, t.domain_open.eventually_mem t.zero] with w hw hw'
    rw [t.param_val hw'] at hw
    simp only [Function.comp_apply, ← hw]
    ring
  exact (minusDDC_congr he 1).trans
    ((minusDDC_affine (A.smooth_iff.mp hv t) _ _).trans (one_mul _))

/-- For constant data the smooth leading coefficient has zero
curvature on a full neighbourhood, including transverse directions. -/
theorem constant_near (h : A.Presentation v i H p q) :
    ∀ᶠ y in 𝓝 i.val, ∀ a : A.Index → ℝ, v = a ∘ A.label →
      ∀ᶠ w in 𝓝 y, p w = v (A.primary i) := by
  by_cases hv : ∃ a, v = a ∘ A.label
  · obtain ⟨a, ha⟩ := hv
    exact (eventually_eventually_nhds.mpr (h.constant a ha)).mono fun _ hh _ _ => hh
  exact Eventually.of_forall fun _ a ha => (hv ⟨a, ha⟩).elim

end Presentation

end Branches
end ArchimedeanHeightPairing
