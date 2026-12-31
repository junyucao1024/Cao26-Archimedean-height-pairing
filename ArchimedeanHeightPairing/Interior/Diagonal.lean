module

public import ArchimedeanHeightPairing.Interior.Identification
import Mathlib.Tactic

/-!
# Countable diagonal extraction and moving points

A single sequence must work in overlapping charts. First sample at
countably many sections, using the product of compact intervals.
Uniform local limits can then be evaluated along any moving section.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical

namespace ArchimedeanHeightPairing.Interior

variable {f : ℕ → ℂ → ℝ} {K : Set ℂ} {u : ℂ → ℝ} {r : ℝ} {c : ℂ}

theorem Data.point_compact (h : Data (closedBall c r) f) (hr : 0 < r) :
    ∃ S : Set ℝ, IsCompact S ∧ ∀ n, f n c ∈ S := by
  obtain ⟨g,hg,he⟩ := h.interior hr
  obtain ⟨C,_,hm⟩ := (hg.moduli (a := 1/2) (by norm_num) (by norm_num)).1
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hg.cut.and hm)
  have hh : ∃ z, z ∉ closedBall c r := by
    by_contra! hn
    exact (isCompact_closedBall c r).ne_univ (eq_univ_of_forall hn)
  obtain ⟨z,hz⟩ := hh
  refine ⟨_,((finite_Iio N).image (fun n => f n c)).isCompact.union
    (isCompact_closedBall 0 (C * dist c z ^ (1/2:ℝ))),fun n => ?_⟩
  rcases lt_or_ge n N with hn|hn
  · exact Or.inl (mem_image_of_mem _ hn)
  obtain ⟨⟨_,hs⟩,hb⟩ := hN n hn
  have hz' : g n z = 0 := by_contra fun h => hz (closedBall_subset_closedBall
    (half_le_self hr.le) (hs (subset_tsupport _ h)))
  have ht := hb c z
  rw [hz',sub_zero,(he n c (mem_closedBall_self (by positivity))).self_of_nhds] at ht
  exact Or.inr (mem_closedBall_zero_iff.mpr ht)

theorem simultaneous {ι : Type*} [Countable ι] {a : ι → ℕ → ℝ}
    (h : ∀ i, ∃ S : Set ℝ, IsCompact S ∧ ∀ n, a i n ∈ S) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i, ∃ l, Tendsto (a i ∘ σ) atTop (𝓝 l) := by
  choose S hk hs using h
  obtain ⟨l,_,σ,hσ,ht⟩ := (isCompact_pi_infinite hk).tendsto_subseq
    (x := fun n i => a i n) (fun n i => hs i n)
  exact ⟨σ,hσ,fun i => ⟨l i,tendsto_pi_nhds.mp ht i⟩⟩

theorem moving {z : ℕ → ℂ} (h : TendstoUniformlyOn f u atTop K)
    (hu : ContinuousAt u c) (hz : Tendsto z atTop (𝓝 c)) (hk : K ∈ 𝓝 c) :
    Tendsto (fun n => f n (z n)) atTop (𝓝 (u c)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp := half_pos hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h _ hp, hz.eventually hk,
    Metric.tendsto_nhds.mp (hu.tendsto.comp hz) _ hp] with n hn hs ht
  exact lt_of_le_of_lt (dist_triangle _ (u (z n)) _) (by
    rw [dist_comm (f n _)]
    exact add_halves ε ▸ add_lt_add (hn _ hs) ht)

end ArchimedeanHeightPairing.Interior
