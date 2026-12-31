module

public import ArchimedeanHeightPairing.Asymptotic.LogArea
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import all ArchimedeanHeightPairing.Asymptotic.Rapid
import Mathlib.Tactic

/-!
# Separating the branches by a smooth function of the logarithmic ratio

In a sector with local coordinate y, outside |y| < |s|^δ the
logarithmic correction is at most one fourth of the base logarithm.
Thus the cutoff takes its prescribed value *exactly* there.
-/

public section
noncomputable section

open Filter Set ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry
open scoped Topology ContDiff

namespace ArchimedeanHeightPairing
namespace Model

@[expose] def step (x : ℝ) := Real.smoothTransition (12 * x - 8)

theorem smooth : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem nonneg (x : ℝ) : 0 ≤ step x := Real.smoothTransition.nonneg _
theorem le_one (x : ℝ) : step x ≤ 1 := Real.smoothTransition.le_one _

theorem zero {x : ℝ} (h : x ≤ 2 / 3) : step x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem one {x : ℝ} (h : 3 / 4 ≤ x) : step x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem deriv_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv step x| ≤ C := by
  have hc := (smooth.continuous_deriv (by simp)).abs
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image hc.continuousOn
  have hp : 0 ≤ C := (abs_nonneg _).trans (hC (mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one)))
  refine ⟨C, hp, fun x => ?_⟩
  by_cases h : x ∈ Icc (0 : ℝ) 1
  · exact hC (mem_image_of_mem _ h)
  have he : step =ᶠ[𝓝 x] fun _ => step x := by
    rcases not_and_or.mp h with h|h
    · filter_upwards [gt_mem_nhds (not_le.mp h)] with y hy
      rw [zero (by linarith), zero (x := x) (by linarith)]
    filter_upwards [lt_mem_nhds (not_le.mp h)] with y hy
    rw [one (by linarith), one (x := x) (by linarith)]
  rw [he.deriv_eq, deriv_const', abs_zero]
  exact hp

theorem close {a x : ℝ} {d : ℕ} (hd : d ≠ 0) (ha : a = 0 ∨ a = 1)
    (h : |x - a| ≤ 1 / 4) : step x ^ d = a := by
  rw [abs_le] at h
  rcases ha with rfl|rfl
  · rw [zero (by linarith), zero_pow hd]
  rw [one (by linarith), one_pow]

theorem abs_sub {a : ℝ} (ha : a = 0 ∨ a = 1) (d : ℕ) (x : ℝ) :
    |step x ^ d - a| ≤ 1 := by
  have h₀ := pow_nonneg (nonneg x) d
  have h₁ := pow_le_one₀ (nonneg x) (le_one x) (n := d)
  rw [abs_le]
  rcases ha with rfl|rfl <;> constructor <;> linarith

@[expose] def δ (k : ℝ) := (8 * (|k| + 1))⁻¹
@[expose] def radius (k : ℝ) (s : ℂ) := Real.exp (-δ k * logLength s)

theorem radius_rapid (k : ℝ) : Rapid (radius k) := by
  intro n
  simpa only [Function.comp_def, Real.rpow_natCast, radius] using
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n (δ k)
      (by unfold δ; positivity)).comp tendsto_logLength

theorem edge {k q a : ℝ} {s y : ℂ} (h : 0 < logLength s) (hq : |q| ≤ logLength s / 4)
    (hl : radius k s ≤ ‖y‖) (hu : ‖y‖ ≤ 1) :
    |(a * ell s + q + k * ell y) / ell s - a| ≤ 1 / 4 := by
  have hy : 0 < ‖y‖ := (Real.exp_pos _).trans_le hl
  have hm := Real.log_le_log (Real.exp_pos _) hl
  rw [Real.log_exp] at hm
  have hk : |k| * δ k ≤ 1 / 8 := by
    rw [δ, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hl' : |k * ell y| ≤ logLength s / 4 := by
    rw [abs_mul, ell_eq, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (by norm_num) (Real.log_nonpos hy.le hu))]
    nlinarith [mul_le_mul_of_nonneg_left hm (abs_nonneg k), mul_le_mul_of_nonneg_right hk h.le]
  have hn : ell s ≠ 0 := by rw [ell_length]; exact mul_ne_zero (by norm_num) h.ne'
  rw [div_sub' hn, show a * ell s + q + k * ell y - ell s * a = q + k * ell y by ring,
    abs_div, div_le_iff₀ (abs_pos.mpr hn), ell_length s,
    abs_of_neg (mul_neg_of_neg_of_pos (by norm_num) h)]
  linarith [abs_add_le q (k * ell y)]

end Model
end ArchimedeanHeightPairing
