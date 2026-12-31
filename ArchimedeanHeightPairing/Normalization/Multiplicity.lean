module

public import ArchimedeanHeightPairing.Normalization.Components
public import Mathlib.Analysis.Analytic.Order
import Mathlib.Tactic

/-!
# Multiplicities along the normalized components

Use the order of the parameter on a transverse disc. At an ordinary
point every disc has order at least m and the coordinate transverse
disc attains m. Comparing away from a node then also determines the
multiplicity on the two branches through the node.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {π : Y → ℂ} {x : Y}

namespace Cross

theorem order_lower (c : Cross B π) {p : ℂ → Y}
    (hp : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, B) ω p 0)
    (hx : p 0 ∈ c.e.source) (hz : (c.e (p 0)).1 = 0) :
    (c.m : ℕ∞) ≤ analyticOrderAt (π ∘ p) 0 := by
  let f := fun z => (c.e (p z)).1
  let g := fun z => (c.e (p z)).2
  have ha : ContDiffAt ℂ ω (c.e ∘ p) 0 := ((c.chart hx).comp 0 hp).contDiffAt
  have hf : AnalyticAt ℂ f 0 := ha.fst.analyticAt
  have hg : AnalyticAt ℂ g 0 := ha.snd.analyticAt
  have he : π ∘ p =ᶠ[𝓝 0] (fun _ => c.a) * f ^ c.m * g ^ c.n :=
    (hp.continuousAt.eventually (c.e.open_source.eventually_mem hx)).mono fun _ h => c.eq h
  have h : 1 ≤ analyticOrderAt f 0 :=
    Order.one_le_iff_ne_zero.mpr (hf.analyticOrderAt_ne_zero.mpr hz)
  rw [analyticOrderAt_congr he, analyticOrderAt_mul (analyticAt_const.mul (hf.pow _)) (hg.pow _),
    analyticOrderAt_const_mul (hf.pow _), ite_eq_right c.unit, analyticOrderAt_pow hf, nsmul_eq_mul]
  exact (le_mul_of_one_le_right zero_le h).trans (le_add_of_nonneg_right zero_le)

theorem compare (c d : Cross B π) (hx : x ∈ c.e.source) (hz : (c.e x).1 = 0)
    (hy : x ∈ d.e.source) (hw : (d.e x).1 = 0)
    (hu : (d.e x).2 ≠ 0 ∨ d.n = 0) : c.m ≤ d.m := by
  let w := (d.e x).2
  let p := fun z : ℂ => d.e.symm (z, w)
  have h : (0, w) ∈ d.e.target := by
    change (0, (d.e x).2) ∈ _
    rw [← hw, Prod.mk.eta]
    exact d.e.map_source hy
  have hp0 : p 0 = x := d.left_rep hy hw
  have hp : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, B) ω p 0 :=
    (d.param h).comp (f := fun z : ℂ => (z, w)) 0
      (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt
  have hl := c.order_lower hp (by rwa [hp0]) (by rwa [hp0])
  have ht : Continuous (fun z : ℂ => (z, w)) := continuous_id.prodMk continuous_const
  have he : π ∘ p =ᶠ[𝓝 0] (fun _ => d.a) * (id : ℂ → ℂ) ^ d.m * (fun _ => w ^ d.n) :=
    (ht.continuousAt.eventually (d.e.open_target.eventually_mem h)).mono
      fun z hh => d.formula (z, w) hh
  have hn : w ^ d.n ≠ 0 := by
    rcases hu with hu | hu
    · exact pow_ne_zero _ hu
    · simp [hu]
  rw [analyticOrderAt_congr he, analyticOrderAt_mul_const
    (analyticAt_const.mul (analyticAt_id.pow _)), ite_eq_right hn,
    analyticOrderAt_const_mul (analyticAt_id.pow _), ite_eq_right d.unit,
    analyticOrderAt_pow analyticAt_id, analyticOrderAt_id, nsmul_eq_mul, mul_one] at hl
  exact_mod_cast hl

end Cross

namespace Branches

variable {A : Branches B π}

theorem Point.order_eq {z p : A.Point} (h : p ∈ z.patch) : p.cross.m = z.cross.m := by
  by_cases hn : Node B π p.val
  · rw [z.patch_node h hn]
  have he : (z.cross.e p.val).1 = 0 := by
    obtain ⟨w, hw, rfl⟩ := h
    rw [z.chart_param hw]
  have hp : (p.cross.e p.val).1 = 0 := by rw [p.at_val]; rfl
  have hz : p.cross.n = 0 := not_not.mp (mt p.is_node.mpr hn)
  exact le_antisymm
    (p.cross.compare z.cross p.mem hp (z.patch_source h) he (z.patch_simple h hn))
    (z.cross.compare p.cross (z.patch_source h) he p.mem hp (Or.inr hz))

theorem continuous_order (A : Branches B π) : Continuous (fun z : A.Point => z.cross.m) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact continuousAt_const.congr ((z.patch_open.eventually_mem z.patch_mem).mono
    fun _ hp => (Point.order_eq hp).symm)

variable (A)

@[expose] def mult (i : A.Index) := (A.label_surjective i).choose.cross.m

theorem mult_pos (i : A.Index) : 0 < A.mult i := Cross.pos _

theorem mult_eq (z : A.Point) : A.mult (A.label z) = z.cross.m := by
  have h : (A.label_surjective (A.label z)).choose ∈ (connectedComponent z) := by
    rw [← A.part_eq]
    exact (A.label_surjective (A.label z)).choose_spec
  exact isConnected_connectedComponent.2.constant (A.continuous_order.continuousOn)
    h mem_connectedComponent

theorem label_param (z : A.Point) :
    ∀ᶠ w in 𝓝 (0 : ℂ), A.label (z.param w) = A.label z := by
  have h := (z.param_cont z.zero).eventually (A.label_near (z.param 0))
  simpa only [z.param_zero] using h

/-- The weighted sum of the component degrees, counting every sheet. -/
@[expose] def total (a : A.Index → ℝ) : ℝ := ∑ i, (A.mult i : ℝ) * a i

theorem total_sub (a b : A.Index → ℝ) : A.total (a - b) = A.total a - A.total b := by
  simp only [total, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

end Branches
end ArchimedeanHeightPairing
