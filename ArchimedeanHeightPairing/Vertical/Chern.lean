module

public import ArchimedeanHeightPairing.Vertical.LogMetric
import Mathlib.Tactic

/-!
# Realization of the intersection numbers by Chern forms
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {π : Y → ℂ} {x : Y}
open scoped Matrix
namespace Branches

variable {A : Branches B π} {i : level π 0} {b : A.Index → ℝ} {H q : Y → ℝ} {G : DiscForm Y}


theorem logMetric_exists [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B]
    [T2Space Y] [SecondCountableTopology Y] (hc : Continuous π)
    (hw : ∀ i, ∃ q, A.Weight b H i q) : ∃ G, A.LogMetric b H G := by
  choose q hq using hw
  let f := fun i => DiscForm.dd (q i)
  let U := fun i => {y | SmoothNear B (q i) y ∧
    (π y ≠ 0 → DiscForm.Agrees B (f i) (DiscForm.dd H) y)}
  have hu (i : level π 0) : U i ∈ 𝓝 i.val := by
    filter_upwards [(hq i).smooth.nearby, (hq i).curvature hc] with y hy hy'
    exact ⟨hy, fun hn => (hy' hn).1⟩
  obtain ⟨P⟩ := Partition.exists_near B A.compact hu
  have hs (y : Y) : DiscForm.SmoothAt B (P.combine f) y :=
    P.combine_smooth fun _ h => DiscForm.dd_smooth h.1
  refine ⟨_, hs, fun i => ⟨q i, hq i, ?_⟩⟩
  refine DiscForm.agree_near A (Eventually.of_forall hs)
    ((hq i).smooth.nearby.mono fun _ h => DiscForm.dd_smooth h) ?_
  filter_upwards [hu i, P.sum i.val i.property] with y hy hv hn u z e ha
  subst y
  exact P.combine_eq hv fun j hj => (hj.2 hn u z rfl ha).trans (hy.2 hn u z rfl ha).symm

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {D : Degeneration E X 1} {t : ℂ}
    {R : Resolution B Y D t} {A : Branches B R.π} {b : A.Index → ℝ}

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X]

theorem LogMetric.potential (h : A.LogMetric b H G) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ W : MetricFibre D (s + t),
      let := W.atlas
      let := W.manifold
      Potential W.g (R.den s G) (R.lifted H s) := by
  have hs : ∀ x, R.π x = 0 → ∀ᶠ y in 𝓝 x, R.π y ≠ 0 →
      SplitAt B R.π H 0 G y := by
    intro x hx
    obtain ⟨q, hq, he⟩ := h.chart ⟨x, hx⟩
    filter_upwards [he, hq.curvature R.continuous] with y hy hh hn u z e hu _
    refine ⟨(hh hn).2 u z e hu, ?_⟩
    rw [Pi.zero_apply, Pi.zero_apply, mul_zero, zero_add, hy u z e hu, (hh hn).1 u z e hu]
  filter_upwards [admissible_near R.inside, R.eventually_potential
    (fun _ => DiscForm.SmoothAt.zero) h.smooth hs] with s h' ht W
  have hz : R.Traces s 0 0 := fun _ _ _ _ _ _ => mul_zero _
  simpa only [hz.den_eq W, smul_zero, zero_add] using ht W

variable (A) [T2Space Y] [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B]
    [SecondCountableTopology Y] [MeasurableSpace X] [BorelSpace X]

/-- The degrees defining the matrix can be evaluated using the smooth
curvature of an actual logarithmic metric in ambient directions. -/
theorem chern (b : A.Index → ℝ) :
    ∃ H G, A.LogMetric b H G ∧ A.deg G = A.intersection *ᵥ b := by
  let L := (A.divisor b).L
  obtain ⟨G, hG⟩ := logMetric_exists R.continuous L.weight
  exact ⟨L.H, G, hG, A.column b ⟨L, G, hG.smooth, hG.potential⟩⟩

end Branches
end ArchimedeanHeightPairing
