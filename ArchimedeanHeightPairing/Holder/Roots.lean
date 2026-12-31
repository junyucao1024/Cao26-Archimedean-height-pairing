module

public import ArchimedeanHeightPairing.Holder.Log
public import ArchimedeanHeightPairing.Asymptotic.Sum
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Tactic

/-!
# Pairing the sheets over two nearby parameters

The product formula for the difference of two powers gives one
rotation which works uniformly for every point of a half-disc.
The rotation can depend on the pair of parameters.
-/

public section
noncomputable section

open Filter Set Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry
open scoped Topology ContDiff

namespace ArchimedeanHeightPairing

namespace Holder

theorem rotate {n : ℕ} (hn : 0 < n) (x y : ℂ) :
    ∃ ζ : ℂ, ζ ^ n = 1 ∧ ‖x - ζ * y‖ ^ n ≤ ‖x ^ n - y ^ n‖ := by
  have hp := Complex.isPrimitiveRoot_exp _ hn.ne'
  have h := hp.card_nthRootsFinset
  obtain ⟨ζ, hζ, hb⟩ := (Polynomial.nthRootsFinset n (1 : ℂ)).exists_min_image
    (fun u => ‖x - u * y‖) (Finset.card_pos.mp (h.symm ▸ hn : 0 < _))
  refine ⟨ζ, (Polynomial.mem_nthRootsFinset hn 1).mp hζ, ?_⟩
  rw [hp.pow_sub_pow_eq_prod_sub_mul x y hn, norm_prod]
  simpa only [Finset.prod_const, h] using Finset.prod_le_prod₀
    (fun _ _ => norm_nonneg (x - ζ * y)) hb

theorem match_root {n : ℕ} (hn : 0 < n) (x t : ℂ) :
    ∃ y : ℂ, y ^ n = t ∧ ‖x - y‖ ^ n ≤ ‖x ^ n - t‖ := by
  obtain ⟨ζ, hζ, hb⟩ := rotate hn x (t ^ (n : ℂ)⁻¹)
  rw [Complex.cpow_nat_inv_pow _ hn.ne'] at hb
  exact ⟨_, by rw [mul_pow, hζ, one_mul, Complex.cpow_nat_inv_pow _ hn.ne'], hb⟩

theorem scale_diff {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a - b| ^ n ≤ |a ^ n - b ^ n| := by
  obtain ⟨ζ, hζ, he⟩ := rotate hn a b
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at he
  have hh := abs_norm_sub_norm_le ((a : ℂ)) (ζ * b)
  rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one hζ hn.ne', one_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at hh
  exact (pow_le_pow_left₀ (abs_nonneg _) hh _).trans he

end Holder



variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {π : Y → ℂ}

namespace Cross

variable (c : Cross B π) {s t b b' y : ℂ} {d j : Bool} {r ρ : ℝ}

@[expose] def Matched (s t : ℂ) (d : Bool) (b b' : ℂ) : Prop :=
  ∀ y : ℂ, y ≠ 0 → ‖c.sheet s d b y - c.sheet t d b' y‖ ^ c.m * ‖y‖ ^ c.n ≤
    ‖s - t‖ / ‖c.a‖

theorem match_pair (s t : ℂ) (d : Bool) :
    ∃ ζ ∈ c.roots, ∀ b ∈ c.roots, c.Matched s t d b (b * ζ) := by
  obtain ⟨ζ, hζ, he⟩ := Holder.rotate c.pos
    ((s / c.a * sign d ^ c.n) ^ (c.m : ℂ)⁻¹)
    ((t / c.a * sign d ^ c.n) ^ (c.m : ℂ)⁻¹)
  refine ⟨ζ, c.root_mem.mpr hζ, ?_⟩
  intro b hb y hy
  have hsg : ‖sign d‖ = 1 := by cases d <;> simp [sign]
  rw [Complex.cpow_nat_inv_pow _ c.pos.ne', Complex.cpow_nat_inv_pow _ c.pos.ne',
    ← sub_mul, ← sub_div, norm_mul, norm_pow, hsg, one_pow, mul_one, norm_div] at he
  rw [sheet, sheet, ← sub_div, mul_assoc b ζ, ← mul_sub, norm_div, norm_mul,
    Complex.norm_eq_one_of_pow_eq_one (c.root_mem.mp hb) c.pos.ne', one_mul, div_pow,
    ← norm_pow (((sign d * y) ^ (c.m : ℂ)⁻¹) ^ c.n), pow_right_comm, Complex.cpow_nat_inv_pow _ c.pos.ne', norm_pow, norm_mul,
    hsg, one_mul, div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hy))]
  exact he

theorem root_mul (hb : b ∈ c.roots) (hb' : b' ∈ c.roots) : b * b' ∈ c.roots := by
  rw [root_mem, mul_pow, c.root_mem.mp hb, c.root_mem.mp hb', one_mul]

theorem root_div (hb : b ∈ c.roots) (hb' : b' ∈ c.roots) : b / b' ∈ c.roots := by
  rw [root_mem, div_pow, c.root_mem.mp hb, c.root_mem.mp hb', div_one]

theorem root_ne (hb : b ∈ c.roots) : b ≠ 0 :=
  norm_ne_zero_iff.mp ((Complex.norm_eq_one_of_pow_eq_one (c.root_mem.mp hb)
    c.pos.ne').trans_ne one_ne_zero)

theorem permute (z : Bool → ℂ) (hz : ∀ d, z d ∈ c.roots) (F : Bool × ℂ → ℝ) :
    ∑ i ∈ c.labels, F (i.1, i.2 * z i.1) = ∑ i ∈ c.labels, F i := by
  refine Finset.sum_bij' (fun i _ => (i.1, i.2 * z i.1)) (fun i _ => (i.1, i.2 / z i.1))
    (fun i hi => c.label_mem.mpr (c.root_mul (c.label_mem.mp hi) (hz _)))
    (fun i hi => c.label_mem.mpr (c.root_div (c.label_mem.mp hi) (hz _))) ?_ ?_
    (fun _ _ => rfl)
  · intro i _
    simp [mul_div_cancel_right₀ _ (c.root_ne (hz i.1))]
  · intro i _
    simp [div_mul_cancel₀ _ (c.root_ne (hz i.1))]

theorem compare_scale (hs : s ≠ 0) (ht : t ≠ 0) :
    |c.scale s - c.scale t| ^ (c.m + c.n) ≤ ‖s - t‖ / ‖c.a‖ := by
  have hm := c.pos
  refine (Holder.scale_diff (by omega) (c.scale_pos s).le (c.scale_pos t).le).trans ?_
  rw [c.scale_pow hs, c.scale_pow ht, ← norm_div, sub_div]
  exact abs_norm_sub_norm_le _ _

end Cross
end ArchimedeanHeightPairing
