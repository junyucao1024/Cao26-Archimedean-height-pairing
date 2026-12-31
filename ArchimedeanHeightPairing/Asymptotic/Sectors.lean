module

public import ArchimedeanHeightPairing.Asymptotic.Sheets
import Mathlib.Tactic

/-!
# Two sectors in a normal crossing chart

On |x| ≤ |y| the projection to y has bounded slope. Exchanging the
coordinates, and taking the strict inequality, gives the other sector.
The same construction includes an ordinary multiple component (n = 0).
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {π : Y → ℂ}

namespace Cross

variable (c : Cross B π) {s b y x : ℂ} {d : Bool}
variable {r : ℝ} {j : Bool}

@[expose] def outer (j : Bool) (u v : ℝ) : Prop := if j then u < v else u ≤ v

theorem outer_le {u v : ℝ} (h : outer j u v) : u ≤ v := by
  cases j
  · exact h
  · exact le_of_lt h

theorem outer_of_lt {u v : ℝ} (h : u < v) (j : Bool) : outer j u v := by
  cases j
  · exact h.le
  · exact h

@[expose] def sector (r : ℝ) (j : Bool) : Set Plane :=
  {z | z ∈ ball 0 r ∧ (c.n = 0 ∨ outer j ‖z.1‖ ‖z.2‖)}

@[expose] def base (r : ℝ) (d : Bool) := ball (0 : ℂ) r ∩ side d

@[expose] def domain (r : ℝ) (j : Bool) (s : ℂ) (d : Bool) : Set ℂ :=
  base r d ∩ {y | c.n = 0 ∨ outer j (c.scale s) ‖y‖}

theorem base_measurable (r : ℝ) (d : Bool) : MeasurableSet (base r d) :=
  measurableSet_ball.inter (side_measurable d)

theorem domain_measurable (r : ℝ) (j : Bool) (s : ℂ) (d : Bool) :
    MeasurableSet (c.domain r j s d) := by
  apply (base_measurable r d).inter
  by_cases hn : c.n = 0
  · simp [hn]
  · simp only [hn, false_or]
    cases j
    · exact measurableSet_le measurable_const measurable_norm
    · exact measurableSet_lt measurable_const measurable_norm

theorem valid (hy : y ∈ c.domain r j s d) : c.n = 0 ∨ y ≠ 0 :=
  hy.2.imp_right fun h => norm_pos_iff.mp ((c.scale_pos s).trans_le (outer_le h))

theorem missing (hy : y ∈ base r d) (h : y ∉ c.domain r j s d) : ‖y‖ ≤ c.scale s :=
  le_of_not_gt fun h' => h ⟨hy, Or.inr (outer_of_lt h' j)⟩

theorem balance (hs : s ≠ 0) (h : x ^ c.m * y ^ c.n = s / c.a) :
    c.scale s ^ (c.m + c.n) = ‖x‖ ^ c.m * ‖y‖ ^ c.n := by
  rw [c.scale_pow hs, ← h, norm_mul, norm_pow, norm_pow]

theorem outer_iff (hs : s ≠ 0) (h : x ^ c.m * y ^ c.n = s / c.a) (j : Bool) :
    outer j (c.scale s) ‖y‖ ↔ outer j ‖x‖ ‖y‖ := by
  have hm := c.pos
  have hp : c.m + c.n ≠ 0 := by omega
  have hn : 0 < ‖y‖ ^ c.n := pos_of_mul_pos_right
    (by rw [← c.balance hs h]; exact pow_pos (c.scale_pos s) _) (by positivity)
  cases j
  · change c.scale s ≤ ‖y‖ ↔ ‖x‖ ≤ ‖y‖
    rw [← pow_le_pow_iff_left₀ (c.scale_pos _).le (norm_nonneg _) hp, c.balance hs h,
      pow_add, mul_le_mul_iff_left₀ hn, pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hm.ne']
  · change c.scale s < ‖y‖ ↔ ‖x‖ < ‖y‖
    rw [← pow_lt_pow_iff_left₀ (c.scale_pos _).le (norm_nonneg _) hp, c.balance hs h,
      pow_add, mul_lt_mul_iff_left₀ hn, pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hm.ne']

theorem x_le (hs : s ≠ 0) (hb : b ∈ c.roots) (hy : y ∈ c.domain r j s d) :
    ‖c.sheet s d b y‖ ≤ c.scale s := by
  have he := c.balance hs (c.sheet_pow s d hb (c.valid hy))
  have hn : c.scale s ^ c.n ≤ ‖y‖ ^ c.n := by
    rcases hy.2 with hn|ho
    · simp [hn]
    · exact pow_le_pow_left₀ (c.scale_pos s).le (outer_le ho) _
  rw [pow_add] at he
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (c.scale_pos s).le c.pos.ne',
    ← mul_le_mul_iff_left₀ (pow_pos (c.scale_pos s) c.n), he]
  exact mul_le_mul_of_nonneg_left hn (by positivity)

theorem plane_ball : (x, y) ∈ ball (0 : Plane) r ↔ ‖x‖ < r ∧ ‖y‖ < r := by
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]

@[expose] def graph (s : ℂ) (d : Bool) (b y : ℂ) : Plane := (c.sheet s d b y, y)

theorem graph_mem (hs : s ≠ 0) (hr : c.scale s < r) (hb : b ∈ c.roots)
    (hy : y ∈ c.domain r j s d) : c.graph s d b y ∈ c.sector r j := by
  refine ⟨plane_ball.mpr ⟨(c.x_le hs hb hy).trans_lt hr, mem_ball_zero_iff.mp hy.1.1⟩,
    hy.2.imp_right ?_⟩
  exact (c.outer_iff hs (c.sheet_pow s d hb (c.valid hy)) j).mp

theorem graph_surj (hs : s ≠ 0) {z : Plane} (hz : z ∈ c.sector r j)
    (h : c.a * z.1 ^ c.m * z.2 ^ c.n = s) :
    ∃ d b, b ∈ c.roots ∧ z.2 ∈ c.domain r j s d ∧ c.graph s d b z.2 = z := by
  have he : z.1 ^ c.m * z.2 ^ c.n = s / c.a := by
    rw [eq_div_iff c.unit, ← h]; ring
  obtain ⟨d, hd⟩ := side_exists z.2
  obtain ⟨b, hb, hx⟩ := c.cover hs d he
  exact ⟨d, b, hb, ⟨⟨mem_ball_zero_iff.mpr (plane_ball.mp hz.1).2, hd⟩,
    hz.2.imp_right (c.outer_iff hs he j).mpr⟩, Prod.ext hx rfl⟩

@[expose] def speed : ℝ := c.n / c.m

theorem speed_nonneg : 0 ≤ c.speed := by unfold speed; positivity

theorem deriv_norm (hs : s ≠ 0) (hb : b ∈ c.roots) (hy : y ∈ c.domain r j s d) :
    ‖deriv (c.sheet s d b) y‖ = c.speed * ‖c.sheet s d b y‖ / ‖y‖ := by
  rw [c.sheet_deriv hs hb hy.1.2 (c.valid hy), norm_div, norm_mul, norm_neg, norm_div,
    Complex.norm_natCast, Complex.norm_natCast, speed]

theorem slope (hs : s ≠ 0) (hb : b ∈ c.roots) (hy : y ∈ c.domain r j s d) :
    ‖deriv (c.sheet s d b) y‖ ≤ c.speed := by
  rw [c.deriv_norm hs hb hy]
  rcases hy.2 with hn|ho
  · simp [speed, hn]
  · rw [div_le_iff₀ ((c.scale_pos _).trans_le (outer_le ho))]
    exact mul_le_mul_of_nonneg_left ((c.x_le hs hb hy).trans (outer_le ho)) c.speed_nonneg

theorem slope_decay (hs : s ≠ 0) (hb : b ∈ c.roots) (hy : y ∈ c.domain r j s d) :
    ‖deriv (c.sheet s d b) y‖ ≤ c.speed * c.scale s * ‖y‖⁻¹ := by
  rw [c.deriv_norm hs hb hy, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (c.x_le hs hb hy) c.speed_nonneg) (by positivity)

end Cross
end ArchimedeanHeightPairing
