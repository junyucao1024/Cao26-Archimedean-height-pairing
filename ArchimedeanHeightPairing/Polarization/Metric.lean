module

public import ArchimedeanHeightPairing.Hodge.Closed
public import TauCeti.Geometry.Manifold.Projectivization.MFDeriv
import Mathlib.Tactic

/-!
# Positivity of the Fubini–Study potential in the Levi convention
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Polarization


open InnerProductSpace

section Hermitian

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {z v : H}

@[expose] def fs (z : H) := Real.log (‖z‖ ^ 2)

theorem fs_smooth (hz : z ≠ 0) : ContDiffAt ℝ ∞ fs z :=
  (contDiffAt_id.norm_sq ℂ).log (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))

theorem square_hessian (z v : H) :
    second (fun x => ‖x‖ ^ 2) z v = 2 * ‖v‖ ^ 2 := by
  let := InnerProductSpace.rclikeToReal ℂ H
  have he : fderiv ℝ (fun x : H => ‖x‖ ^ 2) =
      (2 • (innerSL ℝ) : H →L[ℝ] H →L[ℝ] ℝ) := fderiv_norm_sq
  rw [second,he,ContinuousLinearMap.fderiv]
  simp only [two_smul]
  change inner ℝ v v + inner ℝ v v = _
  rw [real_inner_self_eq_norm_sq,two_mul]

theorem square_levi (z v : H) :
    levi (fun x => ‖x‖ ^ 2) z v = 4 * ‖v‖ ^ 2 := by
  rw [levi,square_hessian,square_hessian,norm_smul,Complex.norm_I,one_mul]
  ring

theorem square_energy (z v : H) :
    energy (fun x => ‖x‖ ^ 2) z v = 4 * ‖inner ℂ z v‖ ^ 2 := by
  let := InnerProductSpace.rclikeToReal ℂ H
  rw [energy,fderiv_norm_sq_apply]
  simp only [two_smul]
  change (inner ℝ z v + inner ℝ z v) ^ 2 +
    (inner ℝ z (Complex.I • v) + inner ℝ z (Complex.I • v)) ^ 2 = _
  simp only [real_inner_eq_re_inner ℂ,inner_smul_right]
  change ((inner ℂ z v).re + (inner ℂ z v).re) ^ 2 +
    ((Complex.I * inner ℂ z v).re + (Complex.I * inner ℂ z v).re) ^ 2 = _
  rw [Complex.mul_re,Complex.I_re,Complex.I_im,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

theorem fs_positive (hz : z ≠ 0) (hv : v ∉ Submodule.span ℂ {z}) : 0 < levi fs z v := by
  have hn : v ≠ 0 := fun he => hv (he.symm ▸ Submodule.zero_mem _)
  have ht : ‖inner ℂ z v‖ < ‖z‖ * ‖v‖ := by
    refine (norm_inner_le_norm z v).lt_of_ne fun he => ?_
    obtain ⟨r,_,hr⟩ := (norm_inner_eq_norm_iff hz hn).mp he
    exact hv (Submodule.mem_span_singleton.mpr ⟨r,hr.symm⟩)
  have hp := norm_pos_iff.mpr hz
  have hs := pow_lt_pow_left₀ ht (norm_nonneg _) (by decide : 2 ≠ 0)
  rw [mul_pow] at hs
  have hl := levi_scalar (f := fun x : H => ‖x‖ ^ 2) (x := z) (Real.contDiffAt_log.mpr (pow_pos hp 2).ne')
    (show ContDiffAt ℝ 2 (fun x : H => ‖x‖ ^ 2) z from contDiffAt_id.norm_sq ℂ) v
  rw [Real.deriv_log', show deriv (Inv.inv : ℝ → ℝ) (‖z‖ ^ 2) =
    -((‖z‖ ^ 2)^2)⁻¹ from deriv_inv, square_energy,square_levi] at hl
  change 0 < levi (Real.log ∘ fun x : H => ‖x‖ ^ 2) z v
  rw [hl]
  field_simp
  nlinarith

theorem fs_scale (hz : z ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    fs (c • z) = fs z + (Real.log ‖c‖ + Real.log ‖c‖) := by
  rw [fs,fs,norm_smul,mul_pow,Real.log_mul
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hc)) (pow_ne_zero _ (norm_ne_zero_iff.mpr hz)),
    Real.log_pow]
  push_cast
  ring

end Hermitian

end ArchimedeanHeightPairing.Polarization
