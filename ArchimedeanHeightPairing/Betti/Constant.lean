module

public import ArchimedeanHeightPairing.Betti.Rigidity
import Mathlib.Tactic

/-!
# Vanishing shear and locally constant Betti coordinates

Freeze β at the point in question. The holomorphic function T − βτ
has zero derivative there. Taking its imaginary part recovers the
real differential of β. This avoids any use of a complex derivative
for a non-holomorphic real function.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Classical

namespace ArchimedeanHeightPairing.Betti

variable {U : Set ℂ} {τ t : ℂ → ℂ} {s : ℂ}

theorem beta_derivative (ht : DifferentiableAt ℂ t s) (ha : DifferentiableAt ℂ τ s)
    (hp : 0 < (τ s).im) (hs : shear τ t s = 0) :
    HasFDerivAt (y τ t) (0 : ℂ →L[ℝ] ℝ) s := by
  let b := y τ t s
  let g (w) := t w - b * τ w
  have hd : HasDerivAt g 0 s := by
    rw [← hs]
    exact ht.hasDerivAt.sub (ha.hasDerivAt.const_mul _)
  have hg : HasFDerivAt g (0 : ℂ →L[ℝ] ℂ) s := by
    simpa using (hd.hasFDerivAt.restrictScalars ℝ)
  have hi : HasFDerivAt (fun w => (g w).im) (0 : ℂ →L[ℝ] ℝ) s := by
    simpa using! (Complex.imCLM.hasFDerivAt.comp s hg)
  have hz : (g s).im = 0 := by simp [g,b,y,hp.ne']
  have hn : DifferentiableAt ℝ (fun w => (τ w).im) s :=
    Complex.imCLM.differentiableAt.comp s (ha.restrictScalars ℝ)
  have hr := hi.mul (hn.inv hp.ne').hasFDerivAt
  rw [hz, zero_smul, smul_zero, add_zero] at hr
  apply (hr.const_add b).congr_of_eventuallyEq
  filter_upwards [hn.continuousAt.eventually_ne hp.ne'] with w hw
  simp only [Pi.mul_apply, Pi.inv_apply, g, Complex.sub_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  change (t w).im / (τ w).im = _
  field_simp
  ring

theorem local_const (ho : IsOpen U) (hc : IsPreconnected U) (hs : s ∈ U)
    (ha : AnalyticOnNhd ℂ τ U) (ht : AnalyticOnNhd ℂ t U)
    (hp : ∀ w ∈ U, 0 < (τ w).im) (hz : ∀ w ∈ U, shear τ t w = 0) :
    ∀ w ∈ U, t w = (x τ t s:ℂ) + y τ t s * τ w := by
  have hd (w) (hw : w ∈ U) := beta_derivative
    (ht _ hw).differentiableAt (ha _ hw).differentiableAt (hp w hw) (hz w hw)
  have he (w) (hw : w ∈ U) : y τ t w = y τ t s :=
    ho.is_const_of_fderiv_eq_zero hc (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hd w hw).fderiv) hw hs
  let g (w) := t w - y τ t s * τ w
  have hg (w) (hw : w ∈ U) : HasDerivAt g 0 w := by
    rw [← hz w hw, shear, he w hw]
    exact (ht _ hw).differentiableAt.hasDerivAt.sub
      ((ha _ hw).differentiableAt.hasDerivAt.const_mul _)
  intro w hw
  have h : g w = g s := ho.is_const_of_deriv_eq_zero hc
    (fun w hw => (hg w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hg w hw).deriv) hw hs
  unfold g at h
  rw [expand (hp s hs) t, add_sub_cancel_right] at h
  exact sub_eq_iff_eq_add.mp h

theorem constant_near (ha : AnalyticAt ℂ τ s) (ht : AnalyticAt ℂ t s)
    (hp : 0 < (τ s).im) (hz : ∀ᶠ w in 𝓝 s, shear τ t w = 0) :
    ∀ᶠ w in 𝓝 s, t w = (x τ t s:ℂ) + y τ t s * τ w := by
  have hi : ContinuousAt (fun w => (τ w).im) s := Complex.continuous_im.continuousAt.comp
    ha.continuousAt
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp
    (ha.eventually_analyticAt.and (ht.eventually_analyticAt.and
      ((hi.eventually (lt_mem_nhds hp)).and hz)))
  filter_upwards [ball_mem_nhds s hr] with w hw
  exact local_const isOpen_ball isPreconnected_ball (mem_ball_self hr)
    (fun _ h' => (h h').1) (fun _ h' => (h h').2.1) (fun _ h' => (h h').2.2.1)
    (fun _ h' => (h h').2.2.2) w hw

end ArchimedeanHeightPairing.Betti
