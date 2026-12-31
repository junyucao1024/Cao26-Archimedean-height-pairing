module

public import ArchimedeanHeightPairing.Surface.Chart
import Mathlib.Tactic

/-!
# Nodes of the support

A smooth point of a multiple component is a smooth point of the support.
A node can be detected in any normal-crossings chart. The proof uses
the isolated zero theorem on one complex disc.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {π : Y → ℂ} {x : Y}

@[expose] def Node (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [ChartedSpace B Y] (π : Y → ℂ) (x : Y) : Prop :=
  ∃ c : Cross B π, c.centre = x ∧ c.n ≠ 0

theorem Node.central (h : Node B π x) : π x = 0 := by
  obtain ⟨c, rfl, _⟩ := h
  exact c.base_centre

namespace Cross

variable (c : Cross B π)

theorem analytic_branch {p : ℂ → Y} {z : ℂ}
    (hp : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, B) ω p z)
    (hx : p z ∈ c.e.source) (he : ∀ᶠ w in 𝓝 z, π (p w) = 0) :
    (∀ᶠ w in 𝓝 z, (c.e (p w)).1 = 0) ∨ ∀ᶠ w in 𝓝 z, (c.e (p w)).2 = 0 := by
  have ha : ContDiffAt ℂ ω (c.e ∘ p) z := ((c.chart hx).comp z hp).contDiffAt
  rcases ha.fst.analyticAt.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact Or.inl h
  right
  apply ha.snd.analyticAt.frequently_zero_iff_eventually_zero.mp
  apply Eventually.frequently
  filter_upwards [h, (he.and (hp.continuousAt.eventually
    (c.e.open_source.eventually_mem hx))).filter_mono nhdsWithin_le_nhds] with w hw hw'
  exact (((c.central hw'.2).mp hw'.1).resolve_left hw).1

theorem no_retraction (hn : c.n ≠ 0)
    {p : ℂ → Y} {r : Y → ℂ} (hr : ContinuousAt r c.centre)
    (hp : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, B) ω p (r c.centre))
    (hπ : ∀ᶠ z in 𝓝 (r c.centre), π (p z) = 0)
    (he : ∀ᶠ y in 𝓝 c.centre, π y = 0 → p (r y) = y) : False := by
  have hx := he.self_of_nhds c.base_centre
  rcases c.analytic_branch hp (by rw [hx]; exact c.mem) hπ with h | h
  · have hh := (c.right_hol c.zero).continuousAt.eventually
      (show ∀ᶠ y in 𝓝 (c.right 0), _ from (hr.eventually h).and he)
    obtain ⟨w, hw, hw', h₁, h₂⟩ :=
      (Eventually.and (self_mem_nhdsWithin : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ≠ 0)
        ((c.right_near.and hh).filter_mono nhdsWithin_le_nhds)).exists
    rw [h₂ (c.right_base hn hw'), c.right_chart hw'] at h₁
    exact hw h₁
  · have hh := (c.left_hol c.zero).continuousAt.eventually
      (show ∀ᶠ y in 𝓝 (c.left 0), _ from (hr.eventually h).and he)
    obtain ⟨w, hw, hw', h₁, h₂⟩ :=
      (Eventually.and (self_mem_nhdsWithin : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ≠ 0)
        ((c.left_near.and hh).filter_mono nhdsWithin_le_nhds)).exists
    rw [h₂ (c.left_base hw'), c.left_chart hw'] at h₁
    exact hw h₁

theorem simple_left (hx : x ∈ c.e.source)
    (h : (c.e x).2 ≠ 0 ∨ c.n = 0) : ¬Node B π x := by
  rintro ⟨d, rfl, hd⟩
  have hπ := d.base_centre
  have ht : ∀ᶠ y in 𝓝 d.centre, π y = 0 → (c.e y).1 = 0 := by
    have h' : ∀ᶠ y in 𝓝 d.centre, (c.e y).2 ≠ 0 ∨ c.n = 0 := by
      rcases h with h | h
      · exact ((c.e.continuousAt hx).snd.eventually (isOpen_ne.eventually_mem h)).mono
          fun _ h => Or.inl h
      · exact Eventually.of_forall fun _ => Or.inr h
    filter_upwards [c.e.open_source.eventually_mem hx, h'] with y hy hy' hy''
    exact ((c.central hy).mp hy'').resolve_right fun he => hy'.elim
      (fun h => h he.1) fun h => he.2 h
  have hw : (0, (c.e d.centre).2) ∈ c.e.target := by
    rw [← ht.self_of_nhds hπ, Prod.mk.eta]
    exact c.e.map_source hx
  refine d.no_retraction hd (r := fun y => (c.e y).2) (c.e.continuousAt hx).snd
    (c.left_hol hw) ?_ ?_
  · have hc : Continuous (fun w : ℂ => ((0 : ℂ), w)) := continuous_const.prodMk continuous_id
    exact (hc.continuousAt.eventually (c.e.open_target.eventually_mem hw)).mono
      fun _ h => c.left_base h
  · filter_upwards [c.e.open_source.eventually_mem hx, ht] with y hy hy' hπ'
    exact c.left_rep hy (hy' hπ')

theorem node_iff (hx : x ∈ c.e.source) : Node B π x ↔ x = c.centre ∧ c.n ≠ 0 := by
  refine ⟨fun h => ?_, fun ⟨he, hn⟩ => ⟨c, he.symm, hn⟩⟩
  have hn : c.n ≠ 0 := fun hn => c.simple_left hx (Or.inr hn) h
  have h₂ : (c.e x).2 = 0 := by_contra fun h₂ => c.simple_left hx (Or.inl h₂) h
  have h₁ : (c.e x).1 = 0 := by_contra fun h₁ => (c.flip hn).simple_left hx (Or.inl h₁) h
  have he : c.e x = 0 := Prod.ext h₁ h₂
  exact ⟨c.e.injOn hx c.mem (he.trans c.at_centre.symm), hn⟩

theorem nodes_finite (hk : IsCompact (level π 0))
    (h : ∀ x, π x = 0 → ∃ c : Cross B π, c.centre = x) :
    {x | Node B π x}.Finite := by
  let p := fun U : Set Y => (U ∩ {x | Node B π x}).Finite
  have hp : p (level π 0) := by
    refine hk.induction_on (p := p) (by simp [p]) ?_ ?_ ?_
    · exact fun _ _ h h' => h'.subset (inter_subset_inter_left _ h)
    · intro U V hu hv
      simpa only [p, union_inter_distrib_right] using hu.union hv
    · intro y hy
      obtain ⟨c, rfl⟩ := h y hy
      exact ⟨_, mem_nhdsWithin_of_mem_nhds c.source, (finite_singleton c.centre).subset
        fun _ hz => ((c.node_iff hz.1).mp hz.2).1⟩
  exact hp.subset fun _ hx => ⟨Node.central hx, hx⟩

end Cross
end ArchimedeanHeightPairing
