module

public import ArchimedeanHeightPairing.Lelong.Cycle
import Mathlib.Tactic

/-!
# Centred disc parameters on the smooth fibre
-/

public section
noncomputable section

open Filter Set Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing
namespace Lelong

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    {D : Degeneration E X 1} {s : ℂ} {x : level D.π s} {q : ℂ → level D.π s}
    {z : ℂ} {Z : Cycle (level D.π s)} {H v b u : level D.π s → ℝ}

theorem centered_disc (G : MetricFibre D s) (x : level D.π s) :
    ∃ q : ℂ → level D.π s, Disc E q 0 ∧ q 0 = x ∧
      ∀ r : ℝ, 0 < r → q '' ball 0 r ∈ 𝓝 x := by
  let := G.atlas
  let := G.manifold
  let e := extChartAt 𝓘(ℝ, Line) x
  let w := toLine.symm (e x)
  have he : toLine w = e x := toLine.apply_symm_apply _
  have hp : Param E e.symm (toLine w) := by rw [he]; exact G.realizes.param x
  let p := e.symm ∘ toLine
  have hx : x ∈ e.source := mem_extChartAt_source _
  have hw : p w = x := by rw [show p w = e.symm (toLine w) from rfl, he, e.left_inv hx]
  let q (z : ℂ) := p (z + w)
  have hq : q 0 = x := by simp [q, hw]
  refine ⟨q, ?_, hq, ?_⟩
  · obtain ⟨ha, f, hf, hg⟩ := param_disc hp
    have ht : ContDiffAt ℂ ω (fun z => z + w) 0 := contDiffAt_id.add contDiffAt_const
    refine ⟨ha.comp_of_eq ht.contMDiffAt (zero_add w), fun y => f y - w, ?_, ?_⟩
    · change ContMDiffAt _ _ _ _ (p (0+w)).val
      rw [zero_add]
      exact hf.sub contMDiffAt_const
    have ht' : Tendsto (fun z => z + w) (𝓝 0) (𝓝 w) := by
      simpa using! ht.continuousAt.tendsto
    filter_upwards [ht'.eventually hg] with z hz
    exact (congrArg (· - w) hz).trans (add_sub_cancel_right z w)
  intro r hr
  have hc : ContinuousAt (fun y => toLine.symm (e y) - w) x :=
    (toLine.symm.continuous.continuousAt.comp (continuousAt_extChartAt (I := 𝓘(ℝ, Line)) x)).sub continuousAt_const
  have h0 : toLine.symm (e x) - w ∈ ball (0 : ℂ) r := by
    rw [show toLine.symm (e x) = w from rfl, sub_self]
    exact mem_ball_self hr
  filter_upwards [hc.eventually (isOpen_ball.eventually_mem h0), extChartAt_source_mem_nhds (I := 𝓘(ℝ, Line)) x]
    with y hy hy'
  exact ⟨_, hy, by simp only [q, p, Function.comp_apply, sub_add_cancel,
    LinearIsometryEquiv.apply_symm_apply, e.left_inv hy']⟩

theorem locally_injective (hq : Disc E q 0) : ∃ U ∈ 𝓝 (0 : ℂ), InjOn q U := by
  obtain ⟨_, r, _, hr⟩ := hq
  exact ⟨{z | (r ∘ Subtype.val ∘ q) z = id z}, hr, fun _ hu _ hv h =>
    hu.symm.trans ((congrArg (r ∘ Subtype.val) h).trans hv)⟩

theorem smooth_comp (G : MetricFibre D s)
    (hv : let := G.atlas; let := G.manifold; Smooth 1 v) (hq : Disc E q z) :
    ContDiffAt ℝ ∞ (v ∘ q) z := by
  let := G.atlas
  let := G.manifold
  have h := ((G.trace_iff.mpr (potential_curvature G.g hv)) _ _ hq.param).1
  have ht := h.comp (f := toLine) z ((toLine_analytic.of_le (m := ∞) (by simp)).restrict_scalars
    ℝ).contDiffAt
  simpa only [Function.comp_assoc, liftLine, LinearIsometryEquiv.symm_comp_self,
    Function.comp_id] using ht

end Lelong
end ArchimedeanHeightPairing
