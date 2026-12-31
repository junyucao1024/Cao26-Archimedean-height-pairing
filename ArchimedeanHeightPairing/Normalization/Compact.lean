module

public import ArchimedeanHeightPairing.Normalization.Topology
import Mathlib.Tactic

/-!
# Compactness of the normalized central curve

The projection has one point over the smooth support and two over
each crossing. Neighbourhoods of those one or two points capture all
the nearby branches. This also proves compactness without invoking a
general normalization theorem.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {π : Y → ℂ} {x : Y}

namespace Branches

variable (A : Branches B π)

theorem chart_source (hx : π x = 0) : x ∈ (A.chart x hx).e.source := by
  have h := (A.chart x hx).mem
  rwa [A.centre] at h

theorem chart_zero (hx : π x = 0) : (A.chart x hx).e x = 0 := by
  have h := (A.chart x hx).at_centre
  rwa [A.centre] at h

include A in
theorem nodes : {x | Node B π x}.Finite :=
  Cross.nodes_finite A.compact fun x hx => ⟨_, A.centre x hx⟩

theorem over_point (hx : π x = 0) {P : A.Point → Prop} (h₁ : P (A.first x hx))
    (h₂ : ∀ hn, P (A.second x hx hn)) (z : A.Point) (hz : z.val = x) : P z := by
  rcases z with ⟨y, hy, b, hb⟩
  change y = x at hz
  subst y
  cases b
  · exact h₁
  · exact h₂ (hb rfl)

theorem over_near (hx : π x = 0) {P : A.Point → Prop}
    (h : ∀ z : A.Point, z.val = x → ∀ᶠ p in 𝓝 z, P p) :
    ∀ᶠ y in 𝓝 x, ∀ p : A.Point, p.val = y → P p := by
  let c := A.chart x hx
  let z := A.first x hx
  have hf : ContinuousAt c.e x := c.e.continuousAt (A.chart_source hx)
  have h₁ : ∀ᶠ y in 𝓝 x, P (z.param (c.e y).2) := by
    have hh : ∀ᶠ w in 𝓝 (0 : ℂ), P (z.param w) :=
      (z.param_cont z.zero).eventually (by rw [z.param_zero]; exact h z rfl)
    have ht : Tendsto (fun y => (c.e y).2) (𝓝 x) (𝓝 0) := by
      simpa only [show c.e x = 0 from A.chart_zero hx] using! hf.snd.tendsto
    exact ht.eventually hh
  have h₂ : ∀ᶠ y in 𝓝 x, ∀ hn : c.n ≠ 0, P ((A.second x hx hn).param (c.e y).1) := by
    by_cases hn : c.n = 0
    · exact Eventually.of_forall fun _ h => (h hn).elim
    let p := A.second x hx hn
    have hh : ∀ᶠ w in 𝓝 (0 : ℂ), P (p.param w) :=
      (p.param_cont p.zero).eventually (by rw [p.param_zero]; exact h p rfl)
    have hh' : ∀ᶠ y in 𝓝 x, P (p.param (c.e y).1) :=
      by
        have ht : Tendsto (fun y => (c.e y).1) (𝓝 x) (𝓝 0) := by
          simpa only [show c.e x = 0 from A.chart_zero hx] using! hf.fst.tendsto
        exact ht.eventually hh
    exact hh'.mono fun _ h _ => h
  filter_upwards [c.e.open_source.eventually_mem (A.chart_source hx), h₁, h₂] with y hy hy₁ hy₂ p hp
  subst y
  by_cases he : p.val = x
  · exact (h p he).self_of_nhds
  have hn : ¬Node B π p.val := fun hn =>
    he (((c.node_iff hy).mp hn).1.trans (A.centre _ _))
  rcases (c.central hy).mp p.central with h₀ | ⟨h₀, hm⟩
  · exact (z.recover (y := p) hy h₀ hn) ▸ hy₁
  · let u := A.second x hx hm
    have hr : u.param (c.e p.val).1 = p := u.recover hy h₀ hn
    exact hr ▸ hy₂ hm

namespace Point

variable {A}

@[expose] def lineChart (z : A.Point) : OpenPartialHomeomorph A.Point Line :=
  z.localChart.transHomeomorph toLine.toHomeomorph

instance atlas : ChartedSpace Line A.Point where
  atlas := range lineChart
  chartAt := lineChart
  mem_chart_source := patch_mem
  chart_mem_atlas _ := mem_range_self _

instance analytic : IsManifold 𝓘(ℂ, Line) ω A.Point := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩ z hz
  have h := p.transition (p := q) (w := toLine.symm z) hz.1.1 hz.1.2
  exact (toLine_analytic.contDiffAt.comp z
    (h.comp z fromLine_analytic.contDiffAt)).contDiffWithinAt

instance locallyCompact : LocallyCompactSpace A.Point :=
  ChartedSpace.locallyCompactSpace Line _

instance locallyConnected : LocallyConnectedSpace A.Point :=
  ChartedSpace.locallyConnectedSpace Line _

private theorem over_compact (A : Branches B π) (hx : π x = 0) :
    ∃ K : Set A.Point, IsCompact K ∧ ∀ᶠ y in 𝓝 x, ∀ z : A.Point, z.val = y → z ∈ K := by
  obtain ⟨K, hk, hc⟩ := exists_compact_mem_nhds (A.first x hx)
  by_cases hn : (A.chart x hx).n ≠ 0
  · obtain ⟨L, hl, hd⟩ := exists_compact_mem_nhds (A.second x hx hn)
    refine ⟨K ∪ L, hk.union hl, A.over_near hx ?_⟩
    exact A.over_point hx (P := fun z => ∀ᶠ p in 𝓝 z, p ∈ K ∪ L)
      (mem_of_superset hc subset_union_left)
      (fun _ => mem_of_superset hd subset_union_right)
  exact ⟨K, hk, A.over_near hx (A.over_point hx (P := fun z => ∀ᶠ p in 𝓝 z, p ∈ K)
    hc fun h => (hn h).elim)⟩

instance compact : CompactSpace A.Point := by
  let p := fun U : Set Y => ∃ K : Set A.Point, IsCompact K ∧ val ⁻¹' U ⊆ K
  have h : p (level π 0) := by
    refine A.compact.induction_on (p := p) ⟨∅, isCompact_empty, by simp⟩ ?_ ?_ ?_
    · rintro U V h ⟨K, hk, h'⟩
      exact ⟨K, hk, (preimage_mono h).trans h'⟩
    · rintro U V ⟨K, hk, h⟩ ⟨L, hl, h'⟩
      exact ⟨K ∪ L, hk.union hl, union_subset_union h h'⟩
    · intro y hy
      obtain ⟨K, hk, h⟩ := over_compact A hy
      exact ⟨_, mem_nhdsWithin_of_mem_nhds h, K, hk, fun z hz => hz z rfl⟩
  obtain ⟨K, hk, h⟩ := h
  exact ⟨(eq_univ_of_forall fun z => h (show z.val ∈ level π 0 from z.central)) ▸ hk⟩

instance countable : SecondCountableTopology A.Point :=
  ChartedSpace.secondCountable_of_sigmaCompact Line _

end Point
end Branches
end ArchimedeanHeightPairing
