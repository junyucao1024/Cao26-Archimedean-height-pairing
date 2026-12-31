module

public import ArchimedeanHeightPairing.Lelong.Chart
import Mathlib.Tactic

/-!
# Localising a test function in a centred disc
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

variable (G : MetricFibre D s)
    (hv : let := G.atlas; let := G.manifold; Smooth 1 v)

include hv in
theorem curv_zero [IsManifold 𝓘(ℂ, E) ω X] (h : x ∉ tsupport v) :
    let := G.atlas; let := G.manifold; curvature G.g v x = 0 := by
  let := G.atlas
  let := G.manifold
  obtain ⟨p, w, hp, rfl, _⟩ := disc_through G x
  obtain ⟨V, hm, hx⟩ := D.kahler.cover (p w).val
  have hd : dd (v ∘ p) w = 0 :=
    dd_local (hp.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp h))
  have he := disc_curvature (G.trace_iff.mpr (potential_curvature G.g hv)) hp hm hx
  exact (mul_eq_zero.mp (he.trans hd)).resolve_left (area_positive hp hm hx).ne'

namespace Chart

variable (P : Chart D s Z H b)

@[expose] def test (v : level D.π s → ℝ) := P.K.indicator (v ∘ P.p)

theorem test_eq (hz : z ∈ P.K) : P.test v =ᶠ[𝓝 z] v ∘ P.p := by
  filter_upwards [isOpen_ball.eventually_mem hz] with y hy
  exact indicator_of_mem hy _

theorem test_support (hs : tsupport v ⊆ P.window) : tsupport (P.test v) ⊆ P.K := by
  intro z hz
  by_contra hn
  refine absurd hz ?_
  apply notMem_tsupport_iff_eventuallyEq.mpr
  by_cases h : z ∈ closedBall (0 : ℂ) P.r
  · have h' : P.p z ∉ tsupport v := by
      intro hm
      obtain ⟨y, hy, he⟩ := hs hm
      exact hn ((P.inj (ball_subset_closedBall hy) h he) ▸ hy)
    filter_upwards [(P.valid z h).1.continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp h')] with w hw
    change v (P.p w) = 0 at hw
    simp [test, indicator, hw]
  · filter_upwards [isClosed_closedBall.isOpen_compl.eventually_mem h] with w hw
    exact indicator_of_notMem (fun h => hw (ball_subset_closedBall h)) _

theorem test_compact (hs : tsupport v ⊆ P.window) : HasCompactSupport (P.test v) :=
  (isCompact_closedBall 0 P.r).of_isClosed_subset (isClosed_tsupport _)
    ((P.test_support hs).trans ball_subset_closedBall)

include hv in
theorem test_smooth (hs : tsupport v ⊆ P.window) : ContDiff ℝ ∞ (P.test v) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ P.K
  · exact (smooth_comp G hv (P.disc z hz)).congr_of_eventuallyEq (P.test_eq hz)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (mt (fun h => P.test_support hs (a := z) h) hz))

include hv in
theorem test_dd [IsManifold 𝓘(ℂ, E) ω X] (hz : z ∈ P.K) :
    let := G.atlas; let := G.manifold
    areaFactor P.V P.p z * curvature G.g v (P.p z) = dd (P.test v) z := by
  let := G.atlas
  let := G.manifold
  exact (disc_curvature (G.trace_iff.mpr (potential_curvature G.g hv))
    (P.disc z hz) P.frame (P.domain z hz)).trans (minusDDC_congr (P.test_eq hz).symm 1)

theorem test_cycle (hs : tsupport v ⊆ P.window) :
    Z.eval v = (Z (P.p 0) : ℝ) * P.test v 0 := by
  rw [(P.test_eq (v := v) P.center).eq_of_nhds]
  apply Cycle.single
  intro y hy hne
  by_contra hn
  obtain ⟨z, hz, rfl⟩ := hs (subset_tsupport _ hn)
  exact P.isolated z hz (fun he => hne (congrArg P.p he)) hy

end Chart
end Lelong
end ArchimedeanHeightPairing
