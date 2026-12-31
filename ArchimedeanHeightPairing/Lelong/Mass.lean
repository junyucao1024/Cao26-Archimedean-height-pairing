module

public import ArchimedeanHeightPairing.Lelong.Kernel
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

/-!
# Unit mass and concentration at the origin
-/

public section
noncomputable section

open Filter Set Metric MeasureTheory ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ContDiff

namespace ArchimedeanHeightPairing.Lelong

variable {f g : ℂ → ℝ} {z : ℂ} {a r : ℝ}

theorem mass : Integrable (kernel 1) ∧ (∫ z, kernel 1 z) = 1 := by
  let h (x : ℝ) := 1 / (Real.pi * (x^2 + 1)^2)
  let H (x : ℝ) := -(1 / (2 * Real.pi)) / (x^2 + 1)
  have hp (x : ℝ) : 0 < x^2 + 1 := by positivity
  have hd (x : ℝ) (_ : x ∈ Ioi (0 : ℝ)) : HasDerivAt H (x * h x) x := by
    have hh := (hasDerivAt_const x (-(1 / (2 * Real.pi)))).div
      (((hasDerivAt_id' x).pow 2).add_const 1) (hp x).ne'
    convert hh using 1
    unfold h
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  have hc : ContinuousWithinAt H (Ici 0) 0 :=
    (continuous_const.div (by fun_prop : Continuous fun x : ℝ => x^2+1)
      (fun x => (hp x).ne')).continuousWithinAt
  have ht : Tendsto H atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop 1 (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)))
  have hi := integrableOn_Ioi_deriv_of_nonneg hc hd (fun x hx => by
    have hx' : 0 < x := hx
    unfold h
    positivity) ht
  have he := integral_Ioi_of_hasDerivAt_of_tendsto hc hd hi ht
  change Integrable (fun z : ℂ => h ‖z‖) ∧ (∫ z : ℂ, h ‖z‖) = 1
  rw [integrable_fun_norm_addHaar, integral_fun_norm_addHaar volume h]
  simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, he]
  refine ⟨hi, ?_⟩
  have hvol : volume.real (ball (0 : ℂ) 1) = Real.pi := by
    rw [measureReal_def, Complex.volume_ball]
    simp
  rw [hvol]
  unfold H
  field_simp
  ring

theorem kernel_scale (ha : 0 < a) (z : ℂ) :
    kernel (a^2) (a • z) = (a^2)⁻¹ * kernel 1 z := by
  rw [kernel, kernel, norm_smul, Real.norm_of_nonneg ha.le,
    show (a * ‖z‖) ^ 2 + a ^ 2 = a ^ 2 * (‖z‖ ^ 2 + 1) by ring]
  field_simp

theorem rescale (ha : 0 < a) (f : ℂ → ℝ) :
    (∫ z, f z * kernel (a^2) z) = ∫ z, f (a • z) * kernel 1 z := by
  have he := volume.integral_comp_smul (fun z => f z * kernel (a^2) z) a
  simp only [Complex.finrank_real_complex, kernel_scale ha, abs_of_pos
    (by positivity : 0 < (a^2)⁻¹), smul_eq_mul] at he
  simp_rw [mul_left_comm (f (a • _)) ((a^2)⁻¹), integral_const_mul] at he
  exact mul_left_cancel₀ (by positivity : (a^2)⁻¹ ≠ 0) he.symm

theorem delta (hf : Continuous f) (hs : HasCompactSupport f) :
    Tendsto (fun a : ℝ => ∫ z, f z * kernel (a^2) z) (𝓝[>] 0) (𝓝 (f 0)) := by
  obtain ⟨C, hc⟩ := hs.exists_bound_of_continuous hf
  have hk : Continuous (kernel 1) := by
    unfold kernel
    exact continuous_const.div (by fun_prop) (fun _ => by positivity)
  have H : Tendsto (fun a : ℝ => ∫ z, f (a • z) * kernel 1 z) (𝓝[>] 0)
      (𝓝 (∫ z, f 0 * kernel 1 z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => C * ‖kernel 1 z‖)
      (Eventually.of_forall fun a => (show Continuous (fun z => f (a • z) * kernel 1 z) by fun_prop).aestronglyMeasurable) ?_ (mass.1.norm.const_mul _) ?_
    · exact Eventually.of_forall fun a => Eventually.of_forall fun z => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hc _) (norm_nonneg _)
    · refine Eventually.of_forall fun z => ?_
      have ht : Tendsto (fun a : ℝ => a • z) (𝓝[>] 0) (𝓝 0) := by
        simpa using! (continuous_id.smul (continuous_const (y := z))).continuousWithinAt
          (x := (0 : ℝ)) (s := Ioi 0) |>.tendsto
      exact (hf.continuousAt.tendsto.comp ht).mul_const _
  rw [integral_const_mul, mass.2, mul_one] at H
  exact H.congr' (eventually_mem_nhdsWithin.mono fun _ ha => (rescale ha f).symm)

end ArchimedeanHeightPairing.Lelong
