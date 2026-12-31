module

public import ArchimedeanHeightPairing.Holder.Roots
import Mathlib.Tactic

/-!
# Two-parameter variation of a graph and its tangent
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

@[expose] def close (s t : ℂ) (ρ : ℝ) :=
  ‖s - t‖ / ‖c.a‖ ≤ (ρ ^ 2) ^ (c.m + c.n)

theorem close_of_norm (hr : ρ ≤ ‖c.a‖)
    (h : ‖s - t‖ ≤ ρ ^ (2*(c.m+c.n)+1)) : c.close s t ρ := by
  unfold close
  rw [div_le_iff₀ (norm_pos_iff.mpr c.unit), ← pow_mul]
  rw [pow_succ] at h
  exact h.trans (mul_le_mul_of_nonneg_left hr (by rw [pow_mul]; positivity))

theorem close_scale (hs : s ≠ 0) (ht : t ≠ 0) (h : c.close s t ρ) :
    |c.scale s - c.scale t| ≤ ρ ^ 2 := by
  have hm := c.pos
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (sq_nonneg _) (by omega : c.m+c.n ≠ 0)).mp
    ((c.compare_scale hs ht).trans h)

variable {c}

theorem Matched.graph_bound (h : c.Matched s t d b b') (hp : 0 < ρ) (hr : ρ ≤ 1)
    (he : c.close s t ρ) (hy : ρ ≤ ‖y‖) :
    ‖c.sheet s d b y - c.sheet t d b' y‖ ≤ ρ ^ 2 := by
  have hy' := hp.trans_le hy
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (sq_nonneg _) c.pos.ne').mp
  apply le_of_mul_le_mul_right _ (pow_pos hy' c.n)
  refine ((h y (norm_pos_iff.mp hy')).trans he).trans ?_
  rw [pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _)
    ((sq_le hp.le hr).trans hy) _) (by positivity)

theorem Matched.sample_bound (h : c.Matched s t d b b') (hp : 0 < ρ) (hr : ρ ≤ 1)
    (he : c.close s t ρ) (hs : s ≠ 0) (ht : t ≠ 0) (hb : b ∈ c.roots)
    (hb' : b' ∈ c.roots) (hy : ρ ≤ ‖y‖) (hu : y ∈ side d) :
    dist (c.sample s d b y) (c.sample t d b' y) ≤ (1 + c.speed) * ρ := by
  have hy' := hp.trans_le hy
  have hn := norm_pos_iff.mp hy'
  have H := h.graph_bound hp hr he hy
  have hc := c.speed_nonneg
  simp only [sample, graph, Prod.dist_eq, dist_self]
  simp only [dist_eq_norm]
  refine max_le (max_le ((H.trans (sq_le hp.le hr)).trans ?_) (by positivity)) ?_
  · linarith [mul_nonneg hp.le hc]
  rw [c.sheet_deriv hs hb hu (Or.inr hn), c.sheet_deriv ht hb' hu (Or.inr hn),
    ← sub_div, ← mul_sub, norm_div, norm_mul, norm_neg, norm_div, Complex.norm_natCast,
    Complex.norm_natCast, ← speed, div_le_iff₀ hy']
  calc
    _ ≤ c.speed * ρ ^ 2 := mul_le_mul_of_nonneg_left H hc
    _ = c.speed * ρ * ρ := by ring
    _ ≤ _ := by gcongr; linarith

end Cross
end ArchimedeanHeightPairing
