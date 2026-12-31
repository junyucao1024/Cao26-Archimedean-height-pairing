module

public import ArchimedeanHeightPairing.Ricci.Existence
public import CalabiYau.Mathlib.Analysis.Matrix.Hermitian.SimultaneousDiagonalization
import Mathlib.Tactic

/-!
# The pointwise index inequality in complex dimension two

A trace free real (1,1)-form has opposite eigenvalues. Vanishing
determinant forces the form itself to vanish.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Fibre ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc
open ContinuousAlternatingMap TopologicalSpace
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Elliptic

open Two ArchimedeanHeightPairing.LocalGeometry.TestFunction

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {α β Ω : Form E X} {f : X → ℝ} {x : X}
    {S : Symplectic E X} {A B : FormField V X 2}


namespace Two

open scoped ComplexOrder

theorem index {G A : Field} (hG : G.IsPositive) (hA : A.IsOneOne)
    (ht : relTrace G A = 0) :
    A.coeffMatrix.det.re ≤ 0 ∧ (A.coeffMatrix.det.re = 0 → ∀ v, quadratic A v = 0) := by
  have hg := (isPositive_iff.mp hG).2
  obtain ⟨P,d,hp,hd⟩ := hg.exists_simultaneous_diagonalization hA.isHermitian_coeffMatrix
  have he : relTrace G A = d 0 + d 1 := by
    rw [relTrace, Matrix.re_trace_inv_mul_eq_sum_of_conjTranspose_mul_mul_eq hp hd,
      Fin.sum_univ_two]
  have hn : d 1 = -d 0 := by linarith
  have hv : A.coeffMatrix.det.re = G.coeffMatrix.det.re * -(d 0)^2 := by
    have h := Matrix.re_det_eq_re_det_mul_prod_of_conjTranspose_mul_mul_eq hp hd
    rw [Fin.prod_univ_two, hn, mul_neg, ← sq] at h
    exact h
  have hpos := (RCLike.pos_iff.mp hg.det_pos).1
  rw [hv]
  refine ⟨mul_nonpos_of_nonneg_of_nonpos hpos.le (neg_nonpos.mpr (sq_nonneg _)),?_⟩
  intro hz v
  have h₀ : d 0 = 0 :=
    sq_eq_zero_iff.mp (neg_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hpos.ne'))
  have hz' : A.coeffMatrix = 0 := by
    have hu := Matrix.inv_mul_eq_of_conjTranspose_mul_mul_eq hp hd
    have hh : d = 0 := by funext i; fin_cases i <;> simp [hn,h₀]
    simp only [hh,Pi.zero_def,Function.comp_def,RCLike.ofReal_zero,Matrix.diagonal_zero,
      Matrix.mul_zero, Matrix.zero_mul] at hu
    have he := congrArg (G.coeffMatrix * ·) hu
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne'),
      Matrix.one_mul, Matrix.mul_zero] at he
    exact he
  simp [quadratic,hA.apply_I_smul,hz']

end Two

end ArchimedeanHeightPairing.Elliptic
