module

public import ArchimedeanHeightPairing.Dynamics.Ricci
public import CalabiYau.Geometry.Complex.Forms.OneOne
import Mathlib.Tactic

/-!
# Volume of a complex two-form in product coordinates

ArchimedeanHeightPairing records a form by its values on pairs (v, iv). The Calabi–Yau
library works with alternating maps and Hermitian coefficient matrices.
The factor four in the determinant is the square of the factor two in
the evaluation of an alternating (1,1)-form.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Fibre ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ContinuousAlternatingMap TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Elliptic

namespace Two

abbrev V := Space 2
abbrev Field := V [⋀^Fin 2]→L[ℝ] ℝ

@[expose] def basis : Plane ≃L[ℂ] V := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun v => WithLp.toLp _ ![v.1, v.2]
    invFun := fun w => (w 0, w 1)
    left_inv := fun _ => rfl
    right_inv := fun w => by ext i; fin_cases i <;> rfl
    map_add' := fun v w => by ext i; fin_cases i <;> rfl
    map_smul' := fun c v => by ext i; fin_cases i <;> rfl }

@[simp] theorem basis_zero (v : Plane) : basis v 0 = v.1 := rfl
@[simp] theorem basis_one (v : Plane) : basis v 1 = v.2 := rfl

theorem basis_hol : ContDiff ℂ ω basis := basis.toContinuousLinearMap.contDiff
theorem inverse_hol : ContDiff ℂ ω basis.symm := basis.symm.toContinuousLinearMap.contDiff

@[expose] def quadratic (A : Field) (v : Plane) : ℝ :=
  A ![basis v, Complex.I • basis v]

theorem gram {A : Field} (h : A.IsOneOne) :
    Gram.det (quadratic A) = 4 * A.coeffMatrix.det.re := by
  have hm (i j) : star (A.coeffMatrix j i) = A.coeffMatrix i j :=
    Matrix.IsHermitian.ext_iff.mp h.isHermitian_coeffMatrix i j
  have h₀ : (A.coeffMatrix 0 0).im = 0 := by
    have ht := congrArg Complex.im (hm 0 0)
    simp at ht
    linarith
  have h₁ : (A.coeffMatrix 1 1).im = 0 := by
    have ht := congrArg Complex.im (hm 1 1)
    simp at ht
    linarith
  simp [Gram.det,quadratic,h.apply_I_smul,Fin.sum_univ_two,Matrix.det_fin_two,
    ← hm 1 0,h₀,h₁]
  ring

@[expose] def change (D : Plane →L[ℂ] Plane) : V →L[ℂ] V :=
  basis.toContinuousLinearMap.comp (D.comp basis.symm.toContinuousLinearMap)

theorem change_det (D : Plane →L[ℂ] Plane) :
    (EuclideanSpace.clmMatrix (change D)).det = D.det := by
  have h₁ : basis.symm (EuclideanSpace.single 0 1) = horiz := by
    change ((EuclideanSpace.single (0:Fin 2) (1:ℂ)) 0, (EuclideanSpace.single (0:Fin 2) (1:ℂ)) 1) = horiz
    simp [horiz]
  have h₂ : basis.symm (EuclideanSpace.single 1 1) = vert := by
    change ((EuclideanSpace.single (1:Fin 2) (1:ℂ)) 0, (EuclideanSpace.single (1:Fin 2) (1:ℂ)) 1) = vert
    simp [vert]
  rw [det,Matrix.det_fin_two]
  simp [EuclideanSpace.clmMatrix,change,h₁,h₂,mul_comm]

theorem volume_comp {A : Field} (h : A.IsOneOne) (D : Plane →L[ℂ] Plane) :
    Gram.det (fun v => quadratic A (D v)) = 4 * A.coeffMatrix.det.re * ‖D.det‖^2 := by
  let L := change D
  let T := EuclideanSpace.clmMatrix L
  have hv (v : Plane) : L (basis v) = basis (D v) := by simp [L,change]
  have he : (fun v => quadratic A (D v)) =
      quadratic (A.compContinuousLinearMap (L.restrictScalars ℝ)) := by
    funext v
    unfold quadratic
    rw [compContinuousLinearMap_apply]
    congr 1
    funext i
    fin_cases i <;> simp [hv]
  have hd : (T.map star).det = star T.det := by
    simpa using ((starRingEnd ℂ).map_det T).symm
  have ht : T.det * A.coeffMatrix.det * star T.det =
      (Complex.normSq D.det : ℂ) * A.coeffMatrix.det := by
    rw [← Complex.mul_conj,show T.det = D.det from change_det D]
    change _ * _ * star D.det = D.det * star D.det * _
    ring
  rw [he,gram (h.compContinuousLinearMap L),h.coeffMatrix_compContinuousLinearMap,
    Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,hd,ht]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.normSq_eq_norm_sq]
  ring

end Two

end ArchimedeanHeightPairing.Elliptic
