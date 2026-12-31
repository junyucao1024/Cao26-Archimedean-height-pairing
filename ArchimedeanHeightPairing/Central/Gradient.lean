module

public import ArchimedeanHeightPairing.Central.Weyl
import Mathlib.Tactic

/-!
# Complex gradients under holomorphic changes of variable

Both the real Dirichlet density and the coefficient of a two-form
acquire the squared norm of the complex derivative. The formula also
holds for a ramified parametrization.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ContDiff Classical Manifold

namespace ArchimedeanHeightPairing.Central

open InnerProductSpace

variable {f g : ℂ → ℝ} {z : ℂ}

@[expose] def complexGradient (f : ℂ → ℝ) (z : ℂ) : ℂ :=
  fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I

theorem gradient_norm (f : ℂ → ℝ) (z : ℂ) : ‖complexGradient f z‖ ^ 2 = grad f z := by
  rw [Complex.sq_norm]
  simp [complexGradient,Complex.normSq_apply,grad_eq,ArchimedeanHeightPairing.LocalGeometry.TestFunction.energy,pow_two]

theorem gradient_apply (f : ℂ → ℝ) (z v : ℂ) :
    fderiv ℝ f z v = (complexGradient f z * v).re := by
  nth_rw 1 [show v = v.re • (1:ℂ) + v.im • Complex.I by simp]
  rw [map_add,map_smul,map_smul]
  simp [complexGradient]
  ring

theorem grad_comp {q : ℂ → ℂ} (hf : DifferentiableAt ℝ f (q z))
    (hq : DifferentiableAt ℂ q z) :
    grad (f ∘ q) z = ‖fderiv ℂ q z 1‖ ^ 2 * grad f (q z) := by
  let w := fderiv ℂ q z 1
  let a := complexGradient f (q z)
  have hd := hq.hasFDerivAt.restrictScalars ℝ
  have he : fderiv ℝ (f ∘ q) z =
      (fderiv ℝ f (q z)).comp ((fderiv ℂ q z).restrictScalars ℝ) :=
    (hf.hasFDerivAt.comp z hd).fderiv
  have hi : fderiv ℂ q z Complex.I = w * Complex.I := by
    rw [mul_comm]
    simp [w]
  rw [grad_eq,ArchimedeanHeightPairing.LocalGeometry.TestFunction.energy,he,← gradient_norm]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_restrictScalars',
    smul_eq_mul,mul_one,hi,gradient_apply f]
  change (a*w).re ^ 2 + (a*(w*Complex.I)).re ^ 2 = ‖w‖ ^ 2 * ‖a‖ ^ 2
  rw [← mul_assoc,mul_comm (‖w‖ ^ 2),← mul_pow,← norm_mul,Complex.sq_norm]
  simp [Complex.normSq_apply,pow_two]
  ring

theorem grad_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    grad (f-g) z ≤ 2 * (grad f z + grad g z) := by
  have hh (a b : ℝ) : (a-b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a+b)]
  rw [grad_eq,grad_eq,grad_eq]
  have app (T S : ℂ →L[ℝ] ℝ) (v : ℂ) : (T-S) v = T v - S v := rfl
  simp only [ArchimedeanHeightPairing.LocalGeometry.TestFunction.energy,(hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv,
    app]
  linarith only [hh (fderiv ℝ f z 1) (fderiv ℝ g z 1),
    hh (fderiv ℝ f z (Complex.I • (1 : ℂ))) (fderiv ℝ g z (Complex.I • (1 : ℂ)))]

theorem grad_nonneg (f : ℂ → ℝ) (z : ℂ) : 0 ≤ grad f z := by
  rw [← gradient_norm]
  positivity

end ArchimedeanHeightPairing.Central
