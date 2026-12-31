module

public import ArchimedeanHeightPairing.Holder.Compare
import Mathlib.Tactic

/-!
# Hölder estimates for the sum over a sector

The constant is uniform over all rotations of the sheets, so the
pairwise choice of labelling disappears from the integral.
-/

public section
noncomputable section

open Filter Set Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry
open scoped Topology ContDiff

namespace ArchimedeanHeightPairing

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {π : Y → ℂ}

namespace Cross

variable (c : Cross B π) {s t b b' y : ℂ} {d j : Bool} {r ρ : ℝ}
variable {P : Profile} {g : ℂ → ℝ}

variable {c}

namespace Controlled

theorem sheet_bound (h : c.Controlled r P) (hr : r ≤ 1) (hg : LogWeight g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {s t b b' : ℂ} {d j : Bool} {ρ : ℝ},
    0 < ρ → ρ ≤ 1 → c.close s t ρ → s ≠ 0 → t ≠ 0 → c.scale s < r → c.scale t < r →
    b ∈ c.roots → b' ∈ c.roots → c.Matched s t d b b' →
    |(∫ y in c.domain r j s d, P (c.sample s d b y) * g y) -
     (∫ y in c.domain r j t d, P (c.sample t d b' y) * g y)| ≤ K * ρ := by
  obtain ⟨C, hc, H⟩ := h.pair_bound hr hg
  refine ⟨|C * ((∫ y in ball (0 : ℂ) r, majorant y) + 8 * Real.pi)|,
    abs_nonneg _, ?_⟩
  intro s t b b' d j ρ hp hd he hs ht hs' ht' hb hb' hpair
  have hint {u a : ℂ} (hu : u ≠ 0) (hu' : c.scale u < r) (ha : a ∈ c.roots) :
      IntegrableOn (fun y => c.masked r j d P u a y * g y) (ball (0 : ℂ) r) := by
    rw [c.mask_mul]
    exact ((h.moving hr hg hu hu' ha j d).integrable_indicator
      (c.domain_measurable _ _ _ _)).integrableOn
  rw [← c.mask_integral, ← c.mask_integral, ← integral_sub (hint hs hs' hb) (hint ht ht' hb'),
    ← Real.norm_eq_abs]
  refine le_trans ?_ ((c.error_integral (hs'.le.trans hr) (ht'.le.trans hr)
    (c.close_scale hs ht he) hp hc r).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hp.le))
  apply norm_integral_le_of_norm_le (c.error_integrable _ _ _ _ _)
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_punctured] with y hy hn
  exact H hp hd he hs ht hs' ht' hb hb' hpair _ hy hn

theorem near (h : c.Controlled r P) (hp : 0 < r) (hr : r ≤ 1) (hg : LogWeight g)
    (j : Bool) : Holder.Near (c.sectorSum r j P g) := by
  obtain ⟨K, hk, H⟩ := h.sheet_bound hr hg
  have hu : {s : ℂ | s ≠ 0 ∧ c.scale s < r} ∈ 𝓝[≠] (0 : ℂ) :=
    inter_mem self_mem_nhdsWithin (c.scale_rapid.tendsto.eventually (gt_mem_nhds hp))
  refine Holder.Near.small (n := 2*(c.m+c.n)+1) (C := c.labels.card * K)
    (lt_min (norm_pos_iff.mpr c.unit) one_pos) (by omega) (by positivity) hu ?_
  rintro s ⟨hs, hs'⟩ t ⟨ht, ht'⟩ ρ hρ hd he
  have hcl := c.close_of_norm (hd.trans (min_le_left _ _)) he
  choose z hz hpair using c.match_pair s t
  unfold sectorSum
  rw [← c.permute z hz (fun i => ∫ y in c.domain r j t i.1, P (c.sample t i.1 i.2 y) * g y),
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ c.labels, K * ρ := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hb := c.label_mem.mp hi
      exact H hρ (hd.trans (min_le_right _ _)) hcl hs ht hs' ht' hb
        (c.root_mul hb (hz _)) (hpair _ _ hb)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

theorem holder (h : c.Controlled r P) (hp : 0 < r) (hr : r ≤ 1) (hg : LogWeight g)
    (j : Bool) : Holder.Value (c.sectorSum r j P g) (c.limitSum r P g) :=
  ⟨h.near hp hr hg j, Specializes.tendsto (h.expansion hp hr hg j)⟩

end Controlled
end Cross
end ArchimedeanHeightPairing
