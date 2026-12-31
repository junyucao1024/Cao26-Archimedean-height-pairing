module

public import ArchimedeanHeightPairing.Fibre.Curvature
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic

/-!
# Directional integration by parts

Work on the plane and on surface charts with the same derivative convention.
-/

public section
noncomputable section

open Filter Set Metric MeasureTheory ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ContDiff

namespace ArchimedeanHeightPairing.Lelong

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] {f g : A → ℝ}

@[expose] def dir (v : A) (f : A → ℝ) (z : A) := fderiv ℝ f z v

theorem dir_smooth (hf : ContDiff ℝ ∞ f) (v : A) : ContDiff ℝ ∞ (dir v f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem dir_support (h : HasCompactSupport f) (v : A) : HasCompactSupport (dir v f) :=
  h.fderiv_apply ℝ v

theorem twice (hf : ContDiff ℝ ∞ f) (v z : A) : dir v (dir v f) z = second f z v := by
  have hd := (hf.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero z
  have he := hd.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
  rw [dir, show fderiv ℝ (dir v f) z = _ from he.fderiv]
  simp [second]

theorem second_smooth (hf : ContDiff ℝ ∞ f) (v : A) :
    ContDiff ℝ ∞ (fun z => second f z v) := by
  simp_rw [← twice hf]
  exact dir_smooth (dir_smooth hf _) _

theorem second_support (hf : ContDiff ℝ ∞ f) (h : HasCompactSupport f) (v : A) :
    HasCompactSupport (fun z => second f z v) := by
  simp_rw [← twice hf]
  exact dir_support (dir_support h _) _

variable [MeasureSpace A] [BorelSpace A] [Measure.IsAddHaarMeasure (volume : Measure A)]

theorem integral_product (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : HasCompactSupport f) : Integrable (fun z => f z * g z) :=
  (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport h.mul_right

variable [FiniteDimensional ℂ A]

theorem parts (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h : HasCompactSupport f)
    (v : A) : (∫ z, f z * dir v g z) = - ∫ z, dir v f z * g z :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (integral_product (dir_smooth hf v) hg (dir_support h v))
    (integral_product hf (dir_smooth hg v) h)
    (integral_product hf hg h) (fun z _ => hf.differentiable (by simp) z)
    (fun z _ => hg.differentiable (by simp) z)

theorem green_dir (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h : HasCompactSupport f)
    (v : A) : (∫ z, f z * second g z v) = ∫ z, second f z v * g z := by
  simp_rw [← twice hf, ← twice hg]
  rw [parts hf (dir_smooth hg _) h, parts (dir_smooth hf _) hg (dir_support h _), neg_neg]

theorem green_general (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h : HasCompactSupport f)
    (v : A) :
    (∫ z, f z * minusDDC g z v) = ∫ z, minusDDC f z v * g z := by
  have hi (v) := integral_product hf (second_smooth hg v) h
  have hi' (v) := integral_product (second_smooth hf v) hg (second_support hf h v)
  simp only [minusDDC, levi, mul_div_assoc', mul_neg, mul_add, div_mul_eq_mul_div,
    neg_mul, add_mul, integral_div, integral_neg, integral_add (hi _) (hi _),
    integral_add (hi' _) (hi' _), green_dir hf hg h]

end ArchimedeanHeightPairing.Lelong
