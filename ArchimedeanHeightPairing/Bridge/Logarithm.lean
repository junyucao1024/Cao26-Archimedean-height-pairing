module

public import ArchimedeanHeightPairing.Surface.Partition
public import ArchimedeanHeightPairing.LocalGeometry.Model
import all ArchimedeanHeightPairing.FibreAnalysis.Applications.Normalization
import Mathlib.Tactic

/-!
# Logarithmic coordinates for the annular interpolation

We keep the manuscript convention log |s|². On the fibres the logarithm
of a nonvanishing holomorphic coordinate is harmonic, including when
the annulus has nontrivial monodromy.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {π : Y → ℂ} {x : Y}

open ArchimedeanHeightPairing.LocalGeometry.TestFunction

@[expose] def ell (s : ℂ) := Real.log (‖s‖ ^ 2)

theorem ell_eq (s : ℂ) : ell s = 2 * Real.log ‖s‖ := by rw [ell, Real.log_pow]; norm_num

theorem ell_length (s : ℂ) : ell s = -2 * logLength s := by
  rw [ell_eq, logLength, neg_mul_neg]

theorem ell_mul {s t : ℂ} (hs : s ≠ 0) (ht : t ≠ 0) : ell (s * t) = ell s + ell t := by
  rw [ell_eq, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hs) (norm_ne_zero_iff.mpr ht),
    ell_eq, ell_eq, mul_add]

theorem ell_pow (s : ℂ) (n : ℕ) : ell (s ^ n) = n * ell s := by
  rw [ell_eq, ell_eq, norm_pow, Real.log_pow, mul_left_comm]

theorem ell_smooth {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ ell z :=
  (contDiff_norm_sq ℝ).contDiffAt.log (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))

theorem ell_tendsto : Tendsto ell (𝓝[≠] (0 : ℂ)) atBot := by
  simp_rw [show ell = fun s => -2 * logLength s from funext ell_length]
  exact tendsto_logLength.const_mul_atTop_of_neg (by norm_num)

theorem minusDDC_add {f g : ℂ → ℝ} {z : ℂ}
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    minusDDC (fun w => f w + g w) z 1 = minusDDC f z 1 + minusDDC g z 1 := by
  change minusDDC (f + g) z 1 = _
  rw [minusDDC, levi_add (hf.of_le (by simp)) (hg.of_le (by simp)), minusDDC, minusDDC]
  ring

theorem minusDDC_affine {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) (a b : ℝ) :
    minusDDC (fun w => a + b * f w) z 1 = b * minusDDC f z 1 := by
  have h := RelativePsh.affine_levi (-a) b (hf.of_le (by simp)) 1
  rw [neg_neg] at h
  rw [minusDDC, h, minusDDC]
  ring

theorem minusDDC_mul {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) (a : ℝ) :
    minusDDC (fun w => a * f w) z 1 = a * minusDDC f z 1 := by
  simpa only [zero_add] using minusDDC_affine hf 0 a

@[simp] theorem minusDDC_const (a : ℝ) (z : ℂ) : minusDDC (fun _ => a) z 1 = 0 := by
  simpa only [zero_mul, add_zero] using minusDDC_affine (contDiffAt_const (x := z) (c := a)) a 0

theorem minusDDC_ell {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℂ ω f z) (hz : f z ≠ 0) :
    minusDDC (ell ∘ f) z 1 = 0 := by
  have hh : ContDiffAt ℝ ∞ (fun w => Real.log ‖f w‖) z :=
    (((hf.of_le (m := ∞) (by simp)).restrict_scalars ℝ).norm ℝ hz).log
      (norm_ne_zero_iff.mpr hz)
  rw [show ell ∘ f = fun w => 2 * Real.log ‖f w‖ from funext fun _ => ell_eq _,
    minusDDC_mul hh, minusDDC, levi_log_norm hf.analyticAt hz]
  ring

namespace Cross

variable (c : Cross B π)

theorem log_eq (hx : x ∈ c.e.source) (hn : π x ≠ 0) :
    ell (π x) = ell c.a + c.m * ell (c.e x).1 + c.n * ell (c.e x).2 := by
  rw [c.eq hx] at hn ⊢
  have h₁ := left_ne_zero_of_mul hn
  rw [ell_mul h₁ (right_ne_zero_of_mul hn), ell_mul c.unit (right_ne_zero_of_mul h₁),
    ell_pow, ell_pow]

theorem snd_ne (hx : x ∈ c.e.source) (hh : c.n ≠ 0) (hn : π x ≠ 0) : (c.e x).2 ≠ 0 :=
  fun h => hn ((c.central hx).mpr (Or.inr ⟨h, hh⟩))

theorem fst_ne (hx : x ∈ c.e.source) (hn : π x ≠ 0) : (c.e x).1 ≠ 0 :=
  fun h => hn ((c.central hx).mpr (Or.inl h))

theorem smooth_fst (hx : x ∈ c.e.source) (hn : (c.e x).1 ≠ 0) :
    SmoothNear B (fun y => ell (c.e y).1) x := by
  unfold SmoothNear
  filter_upwards [c.e.open_source.eventually_mem hx,
    (c.e.continuousAt hx).fst.eventually (isOpen_ne.eventually_mem hn)] with y hy hy'
  exact (ell_smooth hy').contMDiffAt.comp (f := Prod.fst ∘ c.e) y (contDiffAt_fst.contMDiffAt.comp y
    (hol_smooth (c.chart hy)))

theorem smooth_snd (hx : x ∈ c.e.source) (hn : (c.e x).2 ≠ 0) :
    SmoothNear B (fun y => ell (c.e y).2) x := by
  unfold SmoothNear
  filter_upwards [c.e.open_source.eventually_mem hx,
    (c.e.continuousAt hx).snd.eventually (isOpen_ne.eventually_mem hn)] with y hy hy'
  exact (ell_smooth hy').contMDiffAt.comp (f := Prod.snd ∘ c.e) y (contDiffAt_snd.contMDiffAt.comp y
    (hol_smooth (c.chart hy)))

end Cross
end ArchimedeanHeightPairing
