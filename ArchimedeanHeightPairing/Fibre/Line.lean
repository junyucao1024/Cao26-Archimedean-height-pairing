module

public import ArchimedeanHeightPairing.Fibre.Potential
public import ArchimedeanHeightPairing.FibreAnalysis.Geometry.Equation
public import ArchimedeanHeightPairing.LocalGeometry.TestFunction.Levi
import Mathlib.Tactic

/-!
# The complex line and the Levi convention

We use standard area on ℂ. The real form associated to a Kähler potential
restricts to one half of its real Laplacian times standard area.
-/

public section
noncomputable section

open Set Filter MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

@[expose] def toLine : ℂ ≃ₗᵢ[ℂ] Line where
  toFun z := WithLp.toLp _ (fun _ => z)
  invFun z := z 0
  left_inv _ := rfl
  right_inv z := by ext i; fin_cases i; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' z := by
    rw [EuclideanSpace.norm_eq]
    simp
    rfl

@[simp] theorem toLine_apply (z : ℂ) (i) : toLine z i = z := rfl

@[simp] theorem toLine_symm (z : Line) : toLine.symm z = z 0 := rfl

theorem toLine_volume : MeasurePreserving toLine volume volume :=
  ({ toLine.toLinearEquiv.restrictScalars ℝ with norm_map' := toLine.norm_map } :
    ℂ ≃ₗᵢ[ℝ] Line).measurePreserving

theorem toLine_analytic : ContDiff ℂ ω toLine :=
  toLine.toContinuousLinearEquiv.toContinuousLinearMap.contDiff

theorem fromLine_analytic : ContDiff ℂ ω toLine.symm :=
  toLine.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff

@[expose] def axis : Line := toLine 1

theorem axis_ne : axis ≠ 0 := (map_ne_zero_iff toLine toLine.injective).mpr one_ne_zero

@[simp] theorem axis_apply (i) : axis i = 1 := rfl

@[simp] theorem mul_axis (z : Line) : z 0 • axis = z := by
  change toLine.symm z • toLine 1 = z
  rw [← map_smul, smul_eq_mul, mul_one, LinearIsometryEquiv.apply_symm_apply]

theorem levi_complex {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (f : A → ℝ) (z v : A) (c : ℂ) :
    levi f z (c • v) = ‖c‖ ^ 2 * levi f z v := by
  have h : ∀ w : A, c • w = c.re • w + c.im • Complex.I • w := by
    intro w
    rw [← Complex.coe_smul, ← Complex.coe_smul c.im, smul_smul, ← add_smul, Complex.re_add_im]
  have h' : Complex.I • (c • v) = c.re • Complex.I • v + c.im • (-v) := by
    rw [smul_comm, h, smul_smul Complex.I, Complex.I_mul_I, neg_one_smul]
  rw [levi, h', h, Complex.sq_norm, Complex.normSq_apply, levi]
  simp only [second, map_add, map_smul, map_neg, add_apply,
    smul_apply, neg_apply, smul_eq_mul]
  ring

theorem levi_smooth {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {f : A → ℝ} {z : A} (hf : ContDiffAt ℝ ∞ f z) (v : A) :
    ContDiffAt ℝ ∞ (fun w => levi f w v) z := by
  have h := (hf.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  exact ((h.clm_apply contDiffAt_const).clm_apply contDiffAt_const).add
    ((h.clm_apply contDiffAt_const).clm_apply contDiffAt_const)

end ArchimedeanHeightPairing
