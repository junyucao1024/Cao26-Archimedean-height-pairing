module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

/-!
# A punctured-disc estimate for square-integrable holomorphic functions

Apply the mean-value identity to the holomorphic square on the disc
centred at the evaluation point of radius half its distance to the
puncture. Absolute continuity of the integral improves the pointwise
bound to the little-o estimate needed for removability.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology Classical

namespace ArchimedeanHeightPairing.Square

variable {p : ℂ → ℂ} {U : Set ℂ} {s w : ℂ} {r : ℝ}

theorem estimate (hr : 0 ≤ r) (hp : AnalyticOnNhd ℂ p (closedBall w r)) :
    Real.pi * r^2 * ‖p w‖^2 ≤ ∫ z in ball w r, ‖p z‖^2 := by
  have ha : HarmonicOnNhd (fun z => p z ^ 2) (closedBall w r) :=
    fun z hz => ((hp z hz).pow 2).harmonicAt
  have hi := norm_integral_le_integral_norm (μ := volume.restrict (ball w r))
    (fun z => p z ^ 2)
  rw [ha.setIntegral_ball_eq,norm_smul,Real.norm_of_nonneg measureReal_nonneg] at hi
  simp only [norm_pow, measureReal_def,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.coe_toReal, NNReal.coe_real_pi] at hi
  rwa [mul_comm Real.pi]

theorem small (h : ∀ᶠ z in 𝓝[≠] s, z ∈ U) :
    ∀ᶠ w in 𝓝[≠] s, closedBall w (dist w s / 2) ⊆ U := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhdsWithin_iff.mp h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds s (half_pos hε)),
    self_mem_nhdsWithin] with w hw hne
  have hw' := mem_ball.mp hw
  refine fun z hz => he ⟨closedBall_subset_ball' (by linarith : dist w s/2 + dist w s < ε) hz, ?_⟩
  rintro (rfl : z = s)
  have hws : 0 < dist w z := dist_pos.mpr hne
  rw [mem_closedBall,dist_comm] at hz
  linarith

theorem decay (hp : ∀ᶠ z in 𝓝[≠] s, AnalyticAt ℂ p z)
    (hi : Integrable (fun z => ‖p z‖^2)) :
    Tendsto (fun z => p z * (z - s)) (𝓝[≠] s) (𝓝 0) := by
  let B := fun w : ℂ => ball w (dist w s / 2)
  have hb : Tendsto (volume ∘ B) (𝓝[≠] s) (𝓝 0) := by
    have hd : Tendsto (fun w => dist w s / 2) (𝓝[≠] s) (𝓝 0) := by
      simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id (x := s))).dist
        (tendsto_const_nhds (x := s))).div_const (2:ℝ)
    simp only [Function.comp_def, B, Complex.volume_ball]
    have ht := ENNReal.tendsto_ofReal ((hd.pow 2).mul_const (NNReal.pi : ℝ))
    simpa only [zero_pow (by decide : 2 ≠ 0),zero_mul,ENNReal.ofReal_zero,
      ENNReal.ofReal_mul (sq_nonneg (_ : ℝ)), ENNReal.ofReal_pow (by positivity :
        0 ≤ dist (_ : ℂ) s / 2),ENNReal.ofReal_coe_nnreal] using ht
  have ht := hi.tendsto_setIntegral_nhds_zero hb
  have ht' : Tendsto (fun w => ‖p w * (w-s)‖^2) (𝓝[≠] s) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun w => (∫ z in B w, ‖p z‖^2) * (4/Real.pi)) (𝓝[≠] s) (𝓝 0)
        from by simpa using ht.mul_const (4/Real.pi))
      (Eventually.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [small (U := {z | AnalyticAt ℂ p z}) hp] with w hw
    have h := estimate (by positivity : 0 ≤ dist w s / 2) (p := p) hw
    rw [norm_mul,← dist_eq_norm,← mul_div_assoc,le_div_iff₀ Real.pi_pos]
    unfold B
    linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using ht'.sqrt

end ArchimedeanHeightPairing.Square
