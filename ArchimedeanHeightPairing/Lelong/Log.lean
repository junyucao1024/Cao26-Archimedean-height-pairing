module

public import ArchimedeanHeightPairing.Lelong.Mass
public import ArchimedeanHeightPairing.Asymptotic.LogWeight
import Mathlib.Tactic

/-!
# The planar Poincaré–Lelong identity

Against a test function supported in a small disc the proof passes
to the limit on both sides of Green's formula. The logarithm is
locally integrable and the smooth curvature kernels tend to δ₀.
-/

public section
noncomputable section

open Filter Set Metric MeasureTheory ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ContDiff

namespace ArchimedeanHeightPairing.Lelong

variable {f g : ℂ → ℝ} {z : ℂ} {a r : ℝ}

theorem bounded_product (hf : Continuous f) (hs : HasCompactSupport f)
    (hr : r ≤ 1) : IntegrableOn (fun z => f z * ell z) (ball (0 : ℂ) r) := by
  obtain ⟨C, hc⟩ := hs.exists_bound_of_continuous hf
  exact (Cross.logarithm.integrable hr).bdd_mul hf.aestronglyMeasurable
    (Eventually.of_forall hc)

theorem log_approx (hf : Continuous f) (hs : HasCompactSupport f) (hr : r ≤ 1 / 2) :
    Tendsto (fun a : ℝ => ∫ z in ball (0 : ℂ) r, f z * regular (a^2) z) (𝓝[>] 0)
      (𝓝 (∫ z in ball (0 : ℂ) r, f z * ell z)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖f z * ell z‖)
    ?_ ?_ (bounded_product hf hs (show r ≤ 1 by linarith)).norm ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha
    have hp : 0 < a := ha
    exact (hf.mul (smooth_regular (by positivity : 0 < a^2)).continuous).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))]
      with a ha ha'
    have hp : 0 < a := ha
    filter_upwards [Cross.ae_punctured, ae_restrict_mem measurableSet_ball] with z hz hn
    have h0 := norm_pos_iff.mpr hz
    have h1 : square (a ^ 2) z ≤ 1 := by
      unfold square
      have hh := mem_ball_zero_iff.mp hn
      nlinarith
    have h2 : ‖z‖ ^ 2 ≤ square (a ^ 2) z := le_add_of_nonneg_right (sq_nonneg _)
    rw [norm_mul, norm_mul, Real.norm_eq_abs (regular _ _), Real.norm_eq_abs (ell _),
      regular, ell, abs_of_nonpos (Real.log_nonpos (positive (sq_pos_of_pos hp) _).le h1),
      abs_of_nonpos (Real.log_nonpos (sq_nonneg _) (h2.trans h1))]
    exact mul_le_mul_of_nonneg_left (neg_le_neg (Real.log_le_log (by positivity) h2))
      (norm_nonneg _)
  · filter_upwards [Cross.ae_punctured] with z hz
    have ht : Tendsto (fun a : ℝ => square (a^2) z) (𝓝[>] 0) (𝓝 (‖z‖ ^ 2)) := by
      simpa [square] using! (continuous_const (y := ‖z‖^2) |>.add
        (continuous_id.pow 2)).continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0) |>.tendsto
    exact (ht.log (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))).const_mul _

theorem cut_integral (hs : tsupport f ⊆ ball (0 : ℂ) r) (g : ℂ → ℝ) :
    (∫ z in ball (0 : ℂ) r, f z * g z) = ∫ z, f z * g z := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  exact fun z hz => by rw [show f z = 0 from not_ne_iff.mp (fun h => hz (hs (subset_tsupport f h))), zero_mul]

theorem log_identity (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (hr : r ≤ 1 / 2)
    (hu : tsupport f ⊆ ball (0 : ℂ) r) :
    (∫ z in ball (0 : ℂ) r, dd f z * ell z) = -f 0 := by
  refine tendsto_nhds_unique_of_eventuallyEq (log_approx (dd_smooth hf).continuous (dd_compact hs) hr)
    (delta hf.continuous hs).neg ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hp : 0 < a := ha
  have h := sq_pos_of_pos hp
  rw [cut_integral (dd_support.trans hu), ← green hf (smooth_regular h) hs]
  simp only [dd_regular h, mul_neg, integral_neg]

theorem local_identity (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (hr : r ≤ 1 / 2)
    (hu : tsupport f ⊆ ball (0 : ℂ) r) (hg : ContDiff ℝ ∞ g) (b : ℝ) :
    IntegrableOn (fun z => dd f z * (g z + b * ell z)) (ball (0 : ℂ) r) ∧
    (∫ z in ball (0 : ℂ) r, dd f z * (g z + b * ell z)) =
      (∫ z in ball (0 : ℂ) r, f z * dd g z) - b * f 0 := by
  have h1 := (integral_product (dd_smooth hf) hg (dd_compact hs)).integrableOn
    (s := ball (0 : ℂ) r)
  have h2 := (bounded_product (dd_smooth hf).continuous (dd_compact hs)
    (show r ≤ 1 by linarith)).const_mul b
  simp_rw [mul_add, mul_left_comm (dd f _) b]
  refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2, integral_const_mul, log_identity hf hs hr hu,
    cut_integral (dd_support.trans hu), cut_integral hu, green hf hg hs, mul_neg, sub_eq_add_neg]

end ArchimedeanHeightPairing.Lelong
