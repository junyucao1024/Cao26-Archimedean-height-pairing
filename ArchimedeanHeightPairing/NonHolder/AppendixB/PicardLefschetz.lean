module

public import ArchimedeanHeightPairing.NonHolder.Core
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section

/-!
# Tate parameter from a lifted period with prescribed monodromy
-/

set_option autoImplicit false

namespace ArchimedeanHeightPairing.NonHolder.AppendixB

open ArchimedeanHeightPairing.NonHolder.Core
open Complex MeasureTheory Set Filter Metric
open scoped Real Topology

section CoveringMap

/-- Standard universal covering map `E(w) = exp(2π i w)` from the upper half-plane to `ℂ*`. -/
private noncomputable def expCov (w : ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * w)

private lemma two_pi_I_ne_zero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

private lemma expCov_ne_zero (w : ℂ) : expCov w ≠ 0 :=
  Complex.exp_ne_zero _

private lemma norm_expCov (w : ℂ) : ‖expCov w‖ = Real.exp (-2 * Real.pi * w.im) := by
  rw [expCov, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]

private lemma expCov_mem_puncturedDisk {ε₀ : ℝ} (hε₀ : 0 < ε₀) {w : ℂ}
    (hw : w ∈ upperHalfPlaneAbove (-Real.log ε₀ / (2 * Real.pi))) :
    expCov w ∈ puncturedDisk ε₀ := by
  rw [mem_puncturedDisk]
  refine ⟨?_, expCov_ne_zero w⟩
  rw [norm_expCov]
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [mem_upperHalfPlaneAbove, div_lt_iff₀ hpi] at hw
  have hlt : -2 * Real.pi * w.im < Real.log ε₀ := by linarith
  calc
    Real.exp (-2 * Real.pi * w.im) < Real.exp (Real.log ε₀) := Real.exp_lt_exp.mpr hlt
    _ = ε₀ := Real.exp_log hε₀

private lemma log_div_two_pi_I_im (s : ℂ) :
    (Complex.log s / (2 * (Real.pi : ℂ) * Complex.I)).im = -Real.log ‖s‖ / (2 * Real.pi) := by
  have hdiv :
      Complex.log s / (2 * (Real.pi : ℂ) * Complex.I) =
        (-(Complex.I) / (2 * (Real.pi : ℂ))) * Complex.log s := by
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
      exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp [hpi, Complex.I_ne_zero]
    ring_nf
    simp [Complex.I_sq]
  rw [hdiv]
  have hre : (-(Complex.I) / (2 * (Real.pi : ℂ))).re = 0 := by
    have : -(Complex.I) / (2 * (Real.pi : ℂ)) = (-(1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this]; simp
  have him : (-(Complex.I) / (2 * (Real.pi : ℂ))).im = -(1 / (2 * Real.pi)) := by
    have : -(Complex.I) / (2 * (Real.pi : ℂ)) = (-(1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this]; simp
  rw [Complex.mul_im, hre, him, Complex.log_re]
  ring

private lemma expCov_log_div {s : ℂ} (hs : s ≠ 0) :
    expCov (Complex.log s / (2 * (Real.pi : ℂ) * Complex.I)) = s := by
  rw [expCov, mul_div_cancel₀ _ two_pi_I_ne_zero, Complex.exp_log hs]

private lemma log_div_mem_H_cov {ε₀ : ℝ} {s : ℂ} (hs : s ∈ puncturedDisk ε₀) :
    Complex.log s / (2 * (Real.pi : ℂ) * Complex.I) ∈
      upperHalfPlaneAbove (-Real.log ε₀ / (2 * Real.pi)) := by
  rw [mem_upperHalfPlaneAbove, log_div_two_pi_I_im]
  rw [mem_puncturedDisk] at hs
  have hpos : 0 < ‖s‖ := norm_pos_iff.mpr hs.2
  have hlog : Real.log ‖s‖ < Real.log ε₀ := Real.log_lt_log hpos hs.1
  have hpi : 0 < 2 * Real.pi := by positivity
  exact div_lt_div_of_pos_right (neg_lt_neg hlog) hpi

private lemma expCov_eq_expCov_iff (w₁ w₂ : ℂ) :
    expCov w₁ = expCov w₂ ↔ ∃ k : ℤ, w₁ - w₂ = (k : ℂ) := by
  rw [expCov, expCov, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * (w₁ - w₂) =
        2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) := by
      linear_combination hk
    exact mul_left_cancel₀ two_pi_I_ne_zero h1
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : w₁ = w₂ + (k : ℂ) := by linear_combination hk
    rw [h1]
    ring

private lemma expCov_add_int (w : ℂ) (k : ℤ) : expCov (w + (k : ℂ)) = expCov w := by
  rw [expCov_eq_expCov_iff]
  exact ⟨k, by ring⟩

private lemma expCov_zpow (w : ℂ) (k : ℤ) : expCov w ^ k = expCov ((k : ℂ) * w) := by
  rw [expCov, expCov, ← Complex.exp_intCast_mul]
  congr 1
  ring

private lemma add_int_mem_H_cov {c : ℝ} {w : ℂ} (hw : w ∈ upperHalfPlaneAbove c) (k : ℤ) :
    w + (k : ℂ) ∈ upperHalfPlaneAbove c := by
  rw [mem_upperHalfPlaneAbove] at hw ⊢
  simpa using hw

private lemma tauTilde_add_int {c : ℝ} {m : ℤ} {tauTilde : ℂ → ℂ}
    (hmono : ∀ w ∈ upperHalfPlaneAbove c, tauTilde (w + 1) = tauTilde w + (m : ℂ))
    {w : ℂ} (hw : w ∈ upperHalfPlaneAbove c) (k : ℤ) :
    tauTilde (w + (k : ℂ)) = tauTilde w + (k : ℂ) * (m : ℂ) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hwk : w + ((k : ℤ) : ℂ) ∈ upperHalfPlaneAbove c := add_int_mem_H_cov hw (k : ℤ)
    have hstep := hmono (w + ((k : ℤ) : ℂ)) hwk
    have hadd : w + (((k : ℤ) + 1 : ℤ) : ℂ) = (w + ((k : ℤ) : ℂ)) + 1 := by push_cast; ring
    rw [hadd, hstep, ih]
    push_cast
    ring
  | pred k ih =>
    have hwk : w + (((-(k : ℤ) - 1 : ℤ)) : ℂ) ∈ upperHalfPlaneAbove c :=
      add_int_mem_H_cov hw (-(k : ℤ) - 1)
    have hstep := hmono (w + (((-(k : ℤ) - 1 : ℤ)) : ℂ)) hwk
    have hadd : (w + (((-(k : ℤ) - 1 : ℤ)) : ℂ)) + 1 = w + ((-(k : ℤ) : ℤ) : ℂ) := by
      push_cast; ring
    rw [hadd, ih] at hstep
    push_cast at hstep ⊢
    linear_combination -hstep

end CoveringMap

section DescendAndExtend

private lemma differentiableOn_q0 {ε₀ : ℝ} {m : ℤ} {tauTilde : ℂ → ℂ}
    (hε₀ : 0 < ε₀)
    (htau_diff : DifferentiableOn ℂ tauTilde (upperHalfPlaneAbove (-Real.log ε₀ / (2 * Real.pi))))
    (htau_mono : ∀ w ∈ upperHalfPlaneAbove (-Real.log ε₀ / (2 * Real.pi)),
      tauTilde (w + 1) = tauTilde w + (m : ℂ)) :
    let q₀ : ℂ → ℂ := fun s =>
      expCov (tauTilde (Complex.log s / (2 * (Real.pi : ℂ) * Complex.I)))
    (∀ w ∈ upperHalfPlaneAbove (-Real.log ε₀ / (2 * Real.pi)),
      q₀ (expCov w) = expCov (tauTilde w)) ∧
    DifferentiableOn ℂ q₀ (puncturedDisk ε₀) := by
  set c : ℝ := -Real.log ε₀ / (2 * Real.pi)
  set H_cov : Set ℂ := upperHalfPlaneAbove c
  set q₀ : ℂ → ℂ := fun s =>
    expCov (tauTilde (Complex.log s / (2 * (Real.pi : ℂ) * Complex.I)))
  have hq0_eq : ∀ w ∈ H_cov, q₀ (expCov w) = expCov (tauTilde w) := by
    intro w hw
    set s := expCov w
    have hs : s ∈ puncturedDisk ε₀ := expCov_mem_puncturedDisk hε₀ hw
    set w₀ := Complex.log s / (2 * (Real.pi : ℂ) * Complex.I)
    have hE : expCov w₀ = expCov w := expCov_log_div hs.2
    rcases (expCov_eq_expCov_iff w₀ w).mp hE with ⟨k, hk⟩
    have hw0_eq : w₀ = w + (k : ℂ) := by linear_combination hk
    show expCov (tauTilde w₀) = expCov (tauTilde w)
    rw [hw0_eq, tauTilde_add_int htau_mono hw k]
    have : tauTilde w + (k : ℂ) * (m : ℂ) = tauTilde w + ((k * m : ℤ) : ℂ) := by push_cast; ring
    rw [this, expCov_add_int]
  refine ⟨hq0_eq, ?_⟩
  intro s₀ hs₀
  set w₀ := Complex.log s₀ / (2 * (Real.pi : ℂ) * Complex.I)
  have hw₀ : w₀ ∈ H_cov := log_div_mem_H_cov hs₀
  have hE₀ : expCov w₀ = s₀ := expCov_log_div hs₀.2
  let L : ℂ → ℂ := fun s => w₀ + Complex.log (s / s₀) / (2 * (Real.pi : ℂ) * Complex.I)
  let U : Set ℂ := puncturedDisk ε₀ ∩ { s : ℂ | s / s₀ ∈ Complex.slitPlane }
  have hU_open : IsOpen U := by
    refine (Metric.isOpen_ball.sdiff isClosed_singleton).inter ?_
    exact Complex.isOpen_slitPlane.preimage (continuous_id.div_const s₀)
  have hs₀_U : s₀ ∈ U := by
    refine ⟨hs₀, ?_⟩
    show s₀ / s₀ ∈ Complex.slitPlane
    rw [div_self hs₀.2]
    exact Complex.one_mem_slitPlane
  have hL_eq : ∀ s ∈ U, q₀ s = expCov (tauTilde (L s)) := by
    intro s hs
    have hs_ne : s / s₀ ≠ 0 := div_ne_zero hs.1.2 hs₀.2
    have hEL : expCov (L s) = s := by
      rw [expCov]
      have hmul : 2 * (Real.pi : ℂ) * Complex.I * L s =
          2 * (Real.pi : ℂ) * Complex.I * w₀ + Complex.log (s / s₀) := by
        have hcancel :
            2 * (Real.pi : ℂ) * Complex.I *
                (Complex.log (s / s₀) / (2 * (Real.pi : ℂ) * Complex.I)) =
              Complex.log (s / s₀) :=
          mul_div_cancel₀ _ two_pi_I_ne_zero
        calc
          2 * (Real.pi : ℂ) * Complex.I * L s
              = 2 * (Real.pi : ℂ) * Complex.I * w₀ +
                  2 * (Real.pi : ℂ) * Complex.I *
                    (Complex.log (s / s₀) / (2 * (Real.pi : ℂ) * Complex.I)) := mul_add _ _ _
          _ = 2 * (Real.pi : ℂ) * Complex.I * w₀ + Complex.log (s / s₀) := by rw [hcancel]
      rw [hmul, Complex.exp_add, ← expCov, hE₀, Complex.exp_log hs_ne, mul_div_cancel₀ _ hs₀.2]
    have hL_mem : L s ∈ H_cov := by
      rw [mem_upperHalfPlaneAbove]
      have hnorm : ‖expCov (L s)‖ = ‖s‖ := congrArg norm hEL
      rw [norm_expCov] at hnorm
      have hs_lt : ‖s‖ < ε₀ := mem_openDisk.mp hs.1.1
      have hlog : -2 * Real.pi * (L s).im < Real.log ε₀ := by
        rw [← Real.exp_lt_exp, hnorm, Real.exp_log hε₀]
        exact hs_lt
      have hpi : 0 < 2 * Real.pi := by positivity
      rw [div_lt_iff₀ hpi]
      linarith
    calc
      q₀ s = q₀ (expCov (L s)) := by rw [hEL]
      _ = expCov (tauTilde (L s)) := hq0_eq (L s) hL_mem
  have hL_diff : DifferentiableAt ℂ L s₀ := by
    have h1 : DifferentiableAt ℂ (fun s : ℂ => s / s₀) s₀ :=
      differentiableAt_id.div_const s₀
    have h2 : DifferentiableAt ℂ (fun s : ℂ => Complex.log (s / s₀)) s₀ :=
      Complex.differentiableAt_log (by rw [div_self hs₀.2]; exact Complex.one_mem_slitPlane)
        |>.comp s₀ h1
    exact (differentiableAt_const w₀).add (h2.div_const _)
  have hH_open : IsOpen H_cov :=
    isOpen_lt continuous_const Complex.continuous_im
  have hL_s0 : L s₀ = w₀ := by
    simp [L, div_self hs₀.2]
  have htau_at : DifferentiableAt ℂ tauTilde (L s₀) := by
    rw [hL_s0]
    exact htau_diff.differentiableAt (hH_open.mem_nhds hw₀)
  have hcomp_diff : DifferentiableAt ℂ (fun s => expCov (tauTilde (L s))) s₀ := by
    have hinner : DifferentiableAt ℂ (fun s => 2 * (Real.pi : ℂ) * Complex.I * tauTilde (L s)) s₀ :=
      (differentiableAt_const _).mul (htau_at.comp s₀ hL_diff)
    exact Complex.differentiable_exp.differentiableAt.comp s₀ hinner
  have hEq : q₀ =ᶠ[𝓝 s₀] (fun s => expCov (tauTilde (L s))) :=
    Filter.eventuallyEq_of_mem (hU_open.mem_nhds hs₀_U) hL_eq
  exact (hcomp_diff.congr_of_eventuallyEq hEq).differentiableWithinAt

private lemma circleIntegral_logDeriv_eq_zero {ε₀ r : ℝ} {ψ : ℂ → ℂ}
    (hr0 : 0 < r) (hr : r < ε₀) (hψ : IsHolomorphicUnitOn (openDisk ε₀) ψ) :
    circleIntegral (fun z : ℂ => deriv ψ z / ψ z) 0 r = 0 := by
  have hopen : IsOpen (openDisk ε₀) := Metric.isOpen_ball
  have hdiff_dψ : DifferentiableOn ℂ (deriv ψ) (openDisk ε₀) :=
    hψ.1.deriv hopen
  have hdiff_ratio : DifferentiableOn ℂ (fun z => deriv ψ z / ψ z) (openDisk ε₀) :=
    hdiff_dψ.div hψ.1 hψ.2
  have hsub : Metric.closedBall (0 : ℂ) r ⊆ openDisk ε₀ :=
    Metric.closedBall_subset_ball hr
  exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
    hr0.le Set.countable_empty ((hdiff_ratio.continuousOn).mono hsub)
    (fun z hz => hdiff_ratio.differentiableAt (hopen.mem_nhds (hsub (Metric.ball_subset_closedBall hz.1))))

private lemma winding_order_eq_monodromy {ε₀ : ℝ} {m : ℤ} {k : ℕ} {tauTilde q ψ : ℂ → ℂ}
    (hε₀ : 0 < ε₀)
    (htau_diff : DifferentiableOn ℂ tauTilde (upperHalfPlaneAbove (-Real.log ε₀ / (2 * Real.pi))))
    (htau_mono : ∀ w ∈ upperHalfPlaneAbove (-Real.log ε₀ / (2 * Real.pi)),
      tauTilde (w + 1) = tauTilde w + (m : ℂ))
    (hψ : IsHolomorphicUnitOn (openDisk ε₀) ψ)
    (hq_eq : ∀ w ∈ upperHalfPlaneAbove (-Real.log ε₀ / (2 * Real.pi)),
      q (expCov w) = expCov (tauTilde w))
    (hq_fac : ∀ s ∈ openDisk ε₀, q s = s ^ k * ψ s) :
    m = (k : ℤ) := by
  set r : ℝ := ε₀ / 2
  have hr0 : 0 < r := by positivity
  have hr_lt : r < ε₀ := half_lt_self hε₀
  set y₀ : ℝ := -Real.log r / (2 * Real.pi)
  let γ : ℝ → ℂ := fun t => (t : ℂ) + (y₀ : ℂ) * Complex.I
  set c : ℝ := -Real.log ε₀ / (2 * Real.pi)
  set H_cov : Set ℂ := upperHalfPlaneAbove c
  have hH_open : IsOpen H_cov := isOpen_lt continuous_const Complex.continuous_im
  have hγ_mem : ∀ t : ℝ, γ t ∈ H_cov := by
    intro t
    rw [mem_upperHalfPlaneAbove]
    have him : (γ t).im = y₀ := by simp [γ]
    rw [him]
    have hlog : Real.log r < Real.log ε₀ := Real.log_lt_log hr0 hr_lt
    have hpi : 0 < 2 * Real.pi := by positivity
    exact div_lt_div_of_pos_right (neg_lt_neg hlog) hpi
  have hE_γ_eq_circle : ∀ t : ℝ, expCov (γ t) = circleMap 0 r (2 * Real.pi * t) := by
    intro t
    rw [expCov, circleMap, zero_add]
    have hsplit : 2 * (Real.pi : ℂ) * Complex.I * γ t =
        (Real.log r : ℂ) + ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
      dsimp only [γ, y₀]
      have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      push_cast
      field_simp [hpi]
      ring_nf
      simp [Complex.I_sq]
    rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr0]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ 1 t := by
    intro t
    exact (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((y₀ : ℂ) * Complex.I)
  have hE_γ_deriv : ∀ t : ℝ,
      HasDerivAt (fun u : ℝ => expCov (γ u)) (2 * (Real.pi : ℂ) * Complex.I * expCov (γ t)) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ => 2 * (Real.pi : ℂ) * Complex.I * γ u)
        (2 * (Real.pi : ℂ) * Complex.I * 1) t :=
      (hγ_deriv t).const_mul (2 * (Real.pi : ℂ) * Complex.I)
    have h2 : HasDerivAt (fun u : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * γ u))
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * γ t) * (2 * (Real.pi : ℂ) * Complex.I * 1)) t :=
      h1.cexp
    simpa [expCov, mul_comm, mul_left_comm, mul_assoc] using h2
  -- Way 1: integral of log-derivative equals 2πi * m via tauTilde
  let F : ℝ → ℂ := fun t => 2 * (Real.pi : ℂ) * Complex.I * tauTilde (γ t)
  have hF_deriv : ∀ t : ℝ, HasDerivAt F
      (2 * (Real.pi : ℂ) * Complex.I * deriv tauTilde (γ t)) t := by
    intro t
    have htau_at : HasDerivAt tauTilde (deriv tauTilde (γ t)) (γ t) :=
      (htau_diff.differentiableAt (hH_open.mem_nhds (hγ_mem t))).hasDerivAt
    have hcomp : HasDerivAt (fun u : ℝ => tauTilde (γ u)) (deriv tauTilde (γ t) * 1) t :=
      htau_at.comp t (hγ_deriv t)
    simpa [F] using hcomp.const_mul (2 * (Real.pi : ℂ) * Complex.I)
  have hF'_cont : Continuous (fun t : ℝ => 2 * (Real.pi : ℂ) * Complex.I * deriv tauTilde (γ t)) := by
    have hdtau : ContinuousOn (deriv tauTilde) H_cov := (htau_diff.deriv hH_open).continuousOn
    have hγ_cont : Continuous γ :=
      (Complex.continuous_ofReal).add continuous_const
    exact continuous_const.mul (hdtau.comp_continuous hγ_cont hγ_mem)
  have hWay1 :
      (∫ t in (0 : ℝ)..1, 2 * (Real.pi : ℂ) * Complex.I * deriv tauTilde (γ t)) =
        2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF_deriv t)
      (hF'_cont.intervalIntegrable 0 1)]
    dsimp only [F]
    have hγ1 : γ 1 = γ 0 + 1 := by simp [γ, add_comm]
    rw [hγ1, htau_mono (γ 0) (hγ_mem 0)]
    ring
  -- Pointwise equality of log-derivatives on ℝ:
  -- 2πi * tauTilde'(γ t) = 2πi * k + (ψ'(E(γ t)) / ψ(E(γ t))) * (2πi * E(γ t))
  have hpointwise : ∀ t : ℝ,
      2 * (Real.pi : ℂ) * Complex.I * deriv tauTilde (γ t) =
        2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) +
          (deriv ψ (expCov (γ t)) / ψ (expCov (γ t))) *
            (2 * (Real.pi : ℂ) * Complex.I * expCov (γ t)) := by
    intro t
    have hq_comp_eq : (fun u : ℝ => q (expCov (γ u))) = (fun u : ℝ => expCov (tauTilde (γ u))) :=
      funext (fun u => hq_eq (γ u) (hγ_mem u))
    have hq_comp_eq2 :
        (fun u : ℝ => q (expCov (γ u))) = (fun u : ℝ => (expCov (γ u)) ^ k * ψ (expCov (γ u))) := by
      funext u
      exact hq_fac _ (expCov_mem_puncturedDisk hε₀ (hγ_mem u)).1
    have hderiv1 : HasDerivAt (fun u : ℝ => q (expCov (γ u)))
        ((2 * (Real.pi : ℂ) * Complex.I * deriv tauTilde (γ t)) * expCov (tauTilde (γ t))) t := by
      rw [hq_comp_eq]
      have h1 := (hF_deriv t).cexp
      simpa [F, expCov, mul_comm] using h1
    have hopen : IsOpen (openDisk ε₀) := Metric.isOpen_ball
    have hs_mem : expCov (γ t) ∈ openDisk ε₀ := (expCov_mem_puncturedDisk hε₀ (hγ_mem t)).1
    have hψ_at : HasDerivAt ψ (deriv ψ (expCov (γ t))) (expCov (γ t)) :=
      (hψ.1.differentiableAt (hopen.mem_nhds hs_mem)).hasDerivAt
    have hψ_comp : HasDerivAt (fun u : ℝ => ψ (expCov (γ u)))
        (deriv ψ (expCov (γ t)) * (2 * (Real.pi : ℂ) * Complex.I * expCov (γ t))) t :=
      hψ_at.comp t (hE_γ_deriv t)
    have hpow_comp : HasDerivAt (fun u : ℝ => (expCov (γ u)) ^ k)
        ((k : ℂ) * (expCov (γ t)) ^ (k - 1) * (2 * (Real.pi : ℂ) * Complex.I * expCov (γ t))) t :=
      (hE_γ_deriv t).pow k
    have hderiv2 : HasDerivAt (fun u : ℝ => q (expCov (γ u)))
        (((k : ℂ) * (expCov (γ t)) ^ (k - 1) * (2 * (Real.pi : ℂ) * Complex.I * expCov (γ t))) *
            ψ (expCov (γ t)) +
          (expCov (γ t)) ^ k *
            (deriv ψ (expCov (γ t)) * (2 * (Real.pi : ℂ) * Complex.I * expCov (γ t)))) t := by
      rw [hq_comp_eq2]
      exact hpow_comp.mul hψ_comp
    have hdeq := hderiv1.unique hderiv2
    have hq_val : expCov (tauTilde (γ t)) = (expCov (γ t)) ^ k * ψ (expCov (γ t)) := by
      rw [← hq_eq (γ t) (hγ_mem t), hq_fac _ hs_mem]
    have hs_ne : expCov (γ t) ≠ 0 := expCov_ne_zero _
    have hψ_ne : ψ (expCov (γ t)) ≠ 0 := hψ.2 _ hs_mem
    have hq_ne : expCov (tauTilde (γ t)) ≠ 0 := expCov_ne_zero _
    rw [hq_val] at hdeq
    have hpow_mul : (k : ℂ) * (expCov (γ t)) ^ (k - 1) * expCov (γ t) =
        (k : ℂ) * (expCov (γ t)) ^ k := by
      cases k with
      | zero => simp
      | succ k' =>
        simp only [Nat.add_sub_cancel, pow_succ]
        ring
    have hfactor :
        (2 * (Real.pi : ℂ) * Complex.I * deriv tauTilde (γ t)) *
            ((expCov (γ t)) ^ k * ψ (expCov (γ t))) =
          (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) +
            (deriv ψ (expCov (γ t)) / ψ (expCov (γ t))) *
              (2 * (Real.pi : ℂ) * Complex.I * expCov (γ t))) *
            ((expCov (γ t)) ^ k * ψ (expCov (γ t))) := by
      rw [hdeq]
      have hterm1 :
          ((k : ℂ) * (expCov (γ t)) ^ (k - 1) * (2 * (Real.pi : ℂ) * Complex.I * expCov (γ t))) *
              ψ (expCov (γ t)) =
            (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * ((expCov (γ t)) ^ k * ψ (expCov (γ t))) := by
        calc
          ((k : ℂ) * (expCov (γ t)) ^ (k - 1) * (2 * (Real.pi : ℂ) * Complex.I * expCov (γ t))) *
              ψ (expCov (γ t))
              = (2 * (Real.pi : ℂ) * Complex.I) *
                  ((k : ℂ) * (expCov (γ t)) ^ (k - 1) * expCov (γ t)) * ψ (expCov (γ t)) := by ring
          _ = (2 * (Real.pi : ℂ) * Complex.I) * ((k : ℂ) * (expCov (γ t)) ^ k) *
                ψ (expCov (γ t)) := by rw [hpow_mul]
          _ = (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) *
                ((expCov (γ t)) ^ k * ψ (expCov (γ t))) := by ring
      rw [hterm1]
      field_simp [hψ_ne]
    exact mul_right_cancel₀ (hq_val ▸ hq_ne) hfactor
  -- Way 2: integrate RHS and use Cauchy's theorem on deriv ψ / ψ
  have hterm2_int :
      (∫ t in (0 : ℝ)..1,
        (deriv ψ (expCov (γ t)) / ψ (expCov (γ t))) *
          (2 * (Real.pi : ℂ) * Complex.I * expCov (γ t))) = 0 := by
    have hcirc0 : circleIntegral (fun z : ℂ => deriv ψ z / ψ z) 0 r = 0 :=
      circleIntegral_logDeriv_eq_zero hr0 hr_lt hψ
    -- Unfold circleIntegral and change variables θ = 2π t
    have hrew : ∀ t : ℝ,
        (deriv ψ (expCov (γ t)) / ψ (expCov (γ t))) *
          (2 * (Real.pi : ℂ) * Complex.I * expCov (γ t)) =
        (2 * Real.pi : ℝ) •
          (deriv (circleMap 0 r) (2 * Real.pi * t) •
            (deriv ψ (circleMap 0 r (2 * Real.pi * t)) / ψ (circleMap 0 r (2 * Real.pi * t)))) := by
      intro t
      rw [hE_γ_eq_circle t, deriv_circleMap, smul_eq_mul, Complex.real_smul]
      push_cast
      ring
    simp_rw [hrew]
    rw [intervalIntegral.integral_smul]
    have hcomp :=
      intervalIntegral.integral_comp_mul_left
        (fun θ : ℝ => deriv (circleMap 0 r) θ •
          (deriv ψ (circleMap 0 r θ) / ψ (circleMap 0 r θ)))
        (a := (0 : ℝ)) (b := (1 : ℝ)) (c := 2 * Real.pi)
    rw [mul_zero, mul_one] at hcomp
    have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [hcomp hpi_ne, smul_smul, mul_inv_cancel₀ hpi_ne, one_smul]
    exact hcirc0
  have hterm2_cont : Continuous (fun t : ℝ =>
      (deriv ψ (expCov (γ t)) / ψ (expCov (γ t))) *
        (2 * (Real.pi : ℂ) * Complex.I * expCov (γ t))) := by
    have hopen : IsOpen (openDisk ε₀) := Metric.isOpen_ball
    have hratio : ContinuousOn (fun z => deriv ψ z / ψ z) (openDisk ε₀) :=
      ((hψ.1.deriv hopen).div hψ.1 hψ.2).continuousOn
    have hE_cont : Continuous (fun t : ℝ => expCov (γ t)) :=
      Complex.continuous_exp.comp
        (continuous_const.mul ((Complex.continuous_ofReal).add continuous_const))
    exact (hratio.comp_continuous hE_cont (fun t => (expCov_mem_puncturedDisk hε₀ (hγ_mem t)).1)).mul
      (continuous_const.mul hE_cont)
  have hWay2 :
      (∫ t in (0 : ℝ)..1, 2 * (Real.pi : ℂ) * Complex.I * deriv tauTilde (γ t)) =
        2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) := by
    simp_rw [hpointwise]
    rw [intervalIntegral.integral_add intervalIntegrable_const (hterm2_cont.intervalIntegrable 0 1),
      hterm2_int, add_zero, intervalIntegral.integral_const]
    simp
  have hEq : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) := hWay1.symm.trans hWay2
  have hC : (m : ℂ) = (k : ℂ) := mul_left_cancel₀ two_pi_I_ne_zero hEq
  exact_mod_cast hC

end DescendAndExtend

/-- **Lemma B.1 Proof Step (b)**: Picard–Lefschetz monodromy and Tate parameter `q(s) = s^n ψ(s)`. -/
theorem picardLefschetzTateParamStep_proof : PicardLefschetzTateParamStepProp := by
  intro n ε₀ m tauTilde hn hε₀ hm_abs H_cov htau_diff htau_im htau_mono
  -- Step 1: Descend to q₀ on puncturedDisk ε₀
  set q₀ : ℂ → ℂ := fun s =>
    expCov (tauTilde (Complex.log s / (2 * (Real.pi : ℂ) * Complex.I)))
  obtain ⟨hq0_eq, hq0_diff⟩ := differentiableOn_q0 hε₀ htau_diff htau_mono
  have hq0_bound : ∀ s ∈ puncturedDisk ε₀, 0 < ‖q₀ s‖ ∧ ‖q₀ s‖ < 1 := by
    intro s hs
    set w := Complex.log s / (2 * (Real.pi : ℂ) * Complex.I)
    have hw : w ∈ H_cov := log_div_mem_H_cov hs
    have hE : expCov w = s := expCov_log_div hs.2
    have hnorm : ‖q₀ s‖ = Real.exp (-2 * Real.pi * (tauTilde w).im) := by
      rw [← hE]
      have hqw : q₀ (expCov w) = expCov (tauTilde w) := hq0_eq w hw
      rw [hqw, norm_expCov]
    rw [hnorm]
    refine ⟨Real.exp_pos _, ?_⟩
    rw [Real.exp_lt_one_iff]
    have him : 0 < (tauTilde w).im := htau_im w hw
    have hpi : 0 < 2 * Real.pi := by positivity
    nlinarith
  -- Step 2: Removable singularity at 0
  let q : ℂ → ℂ := Function.update q₀ 0 (limUnder (𝓝[≠] (0 : ℂ)) q₀)
  have hq_diff : DifferentiableOn ℂ q (openDisk ε₀) := by
    have hnhds : openDisk ε₀ ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 hε₀
    have hlim_o : (fun s : ℂ => q₀ s - q₀ 0) =o[𝓝[≠] (0 : ℂ)] (fun s : ℂ => (s - 0)⁻¹) := by
      rw [Asymptotics.isLittleO_iff]
      intro C hC
      set M : ℝ := 1 + ‖q₀ 0‖
      have hM_pos : 0 < M := by positivity
      have hopen : openDisk (min ε₀ (C / M)) ∈ 𝓝 (0 : ℂ) :=
        Metric.ball_mem_nhds 0 (lt_min hε₀ (div_pos hC hM_pos))
      filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with s hs_ball hs_ne
      rw [mem_openDisk] at hs_ball
      have hs_p : s ∈ puncturedDisk ε₀ :=
        mem_puncturedDisk.mpr ⟨lt_of_lt_of_le hs_ball (min_le_left _ _), hs_ne⟩
      have hq_lt : ‖q₀ s‖ < 1 := (hq0_bound s hs_p).2
      have hs_lt_CM : ‖s‖ < C / M := lt_of_lt_of_le hs_ball (min_le_right _ _)
      have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
      have hM_le : M ≤ C * ‖s‖⁻¹ := by
        rw [lt_div_iff₀ hM_pos] at hs_lt_CM
        rw [← div_eq_mul_inv, le_div_iff₀ hs_pos]
        linarith
      rw [sub_zero, norm_inv]
      calc
        ‖q₀ s - q₀ 0‖ ≤ ‖q₀ s‖ + ‖q₀ 0‖ := norm_sub_le _ _
        _ ≤ 1 + ‖q₀ 0‖ := by linarith
        _ = M := rfl
        _ ≤ C * ‖s‖⁻¹ := hM_le
    have hdiff_punct : DifferentiableOn ℂ q₀ (openDisk ε₀ \ {0}) := hq0_diff
    exact Complex.differentiableOn_update_limUnder_of_isLittleO hnhds hdiff_punct hlim_o
  have hq_punct : ∀ s ∈ puncturedDisk ε₀, q s = q₀ s := by
    intro s hs
    exact Function.update_of_ne hs.2 _ _
  have hq_eq : ∀ w ∈ H_cov, q (expCov w) = expCov (tauTilde w) := by
    intro w hw
    rw [hq_punct _ (expCov_mem_puncturedDisk hε₀ hw)]
    exact hq0_eq w hw
  have hq_bound : ∀ s ∈ puncturedDisk ε₀, 0 < ‖q s‖ ∧ ‖q s‖ < 1 := by
    intro s hs
    rw [hq_punct s hs]
    exact hq0_bound s hs
  -- Step 3: Order of vanishing at 0 -> q(s) = s^k * ψ(s) with ψ ∈ 𝒪*(𝔻_{ε₀})
  have hq_an : AnalyticAt ℂ q 0 :=
    hq_diff.analyticAt (Metric.ball_mem_nhds 0 hε₀)
  have hq_not_ev0 : ¬ (∀ᶠ s in 𝓝 (0 : ℂ), q s = 0) := by
    intro h0
    rw [Metric.eventually_nhds_iff] at h0
    rcases h0 with ⟨δ, hδ, hδ_eq⟩
    set r := min (ε₀ / 2) (δ / 2)
    have hr_pos : 0 < r := lt_min (half_pos hε₀) (half_pos hδ)
    have hr_lt_ε : r < ε₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀)
    have hr_lt_δ : r < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
    have hr_p : (r : ℂ) ∈ puncturedDisk ε₀ := by
      rw [mem_puncturedDisk, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact ⟨hr_lt_ε, Complex.ofReal_ne_zero.mpr hr_pos.ne'⟩
    have hzero : q (r : ℂ) = 0 := by
      apply hδ_eq
      rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact hr_lt_δ
    have hpos := (hq_bound (r : ℂ) hr_p).1
    rw [hzero, norm_zero] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨k, g, hg_an, hg0_ne, hqg_ev⟩ :=
    (hq_an.exists_eventuallyEq_pow_smul_ne_zero_iff).mpr hq_not_ev0
  let ψ : ℂ → ℂ := fun s => if s = 0 then g 0 else q s / s ^ k
  have hψ_ev : ψ =ᶠ[𝓝 (0 : ℂ)] g := by
    filter_upwards [hqg_ev] with s hs
    by_cases hs0 : s = 0
    · simp [ψ, hs0]
    · simp only [ψ, hs0, ↓reduceIte]
      rw [hs, sub_zero, smul_eq_mul, mul_div_cancel_left₀ _ (pow_ne_zero k hs0)]
  have hψ_unit : IsHolomorphicUnitOn (openDisk ε₀) ψ := by
    refine ⟨?_, ?_⟩
    · intro s hs
      by_cases hs0 : s = 0
      · subst hs0
        exact (hg_an.differentiableAt.congr_of_eventuallyEq hψ_ev).differentiableWithinAt
      · have hopen_p : IsOpen (puncturedDisk ε₀) :=
          Metric.isOpen_ball.sdiff isClosed_singleton
        have hEq_p : ψ =ᶠ[𝓝 s] (fun z => q z / z ^ k) := by
          filter_upwards [hopen_p.mem_nhds ⟨hs, hs0⟩] with z hz
          have hz0 : z ≠ 0 := hz.2
          simp only [ψ, hz0, ↓reduceIte]
        have hdiff_div : DifferentiableAt ℂ (fun z => q z / z ^ k) s :=
          (hq_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hs)).div
            (differentiableAt_id.pow k) (pow_ne_zero k hs0)
        exact (hdiff_div.congr_of_eventuallyEq hEq_p).differentiableWithinAt
    · intro s hs
      by_cases hs0 : s = 0
      · simp [ψ, hs0, hg0_ne]
      · simp only [ψ, hs0, ↓reduceIte]
        have hq_ne : q s ≠ 0 := norm_pos_iff.mp (hq_bound s ⟨hs, hs0⟩).1
        exact div_ne_zero hq_ne (pow_ne_zero k hs0)
  have hq_fac : ∀ s ∈ openDisk ε₀, q s = s ^ k * ψ s := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0
      have h0 := hqg_ev.self_of_nhds
      simpa [ψ, smul_eq_mul] using h0
    · simp only [ψ, hs0, ↓reduceIte]
      rw [mul_div_cancel₀ _ (pow_ne_zero k hs0)]
  -- Step 4: Winding number proves m = k, hence m = n and k = n
  have hmk : m = (k : ℤ) :=
    winding_order_eq_monodromy hε₀ htau_diff htau_mono hψ_unit hq_eq hq_fac
  have hm_nonneg : 0 ≤ m := by rw [hmk]; exact Int.natCast_nonneg k
  have hmn : m = (n : ℤ) := by
    rwa [abs_of_nonneg hm_nonneg] at hm_abs
  have hkn : k = n := by
    have : (k : ℤ) = (n : ℤ) := hmk.symm.trans hmn
    exact_mod_cast this
  have hq_fac_n : ∀ s ∈ openDisk ε₀, q s = s ^ n * ψ s := by
    simpa [hkn] using hq_fac
  have hq0 : q 0 = 0 := by
    have h0 := hq_fac_n 0 (zero_mem_openDisk hε₀)
    have hn0 : n ≠ 0 := by omega
    rw [zero_pow hn0, zero_mul] at h0
    exact h0
  -- Step 5: Assemble all conclusions including Abel-Jacobi orbit equivalence
  refine ⟨hmn, q, ψ, hq_diff, hψ_unit, hq0, hq_eq, hq_bound, hq_fac_n, ?_⟩
  intro w hw
  set s : ℂ := expCov w
  refine ⟨by simp, ?_, ?_⟩
  · intro ζ hζ
    refine ⟨Complex.log ζ / (2 * (Real.pi : ℂ) * Complex.I), ?_⟩
    exact expCov_log_div hζ
  · intro z₁ z₂
    constructor
    · rintro ⟨k₁, k₂, hrel⟩
      refine ⟨expCov_ne_zero z₁, expCov_ne_zero z₂, k₂, ?_⟩
      have hz₁ : z₁ = z₂ + (k₁ : ℂ) + (k₂ : ℂ) * tauTilde w := by linear_combination hrel
      show expCov z₁ = q (expCov w) ^ k₂ * expCov z₂
      rw [hq_eq w hw, expCov_zpow]
      rw [hz₁, expCov, expCov, expCov, ← Complex.exp_add]
      have hdiff :
          2 * (Real.pi : ℂ) * Complex.I * (z₂ + (k₁ : ℂ) + (k₂ : ℂ) * tauTilde w) =
            (2 * (Real.pi : ℂ) * Complex.I * ((k₂ : ℂ) * tauTilde w) +
              2 * (Real.pi : ℂ) * Complex.I * z₂) + (k₁ : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · rintro ⟨_, _, k₂, hrel⟩
      change expCov z₁ = q (expCov w) ^ k₂ * expCov z₂ at hrel
      rw [hq_eq w hw, expCov_zpow] at hrel
      have hmul : expCov ((k₂ : ℂ) * tauTilde w) * expCov z₂ =
          expCov ((k₂ : ℂ) * tauTilde w + z₂) := by
        rw [expCov, expCov, expCov, ← Complex.exp_add, mul_add]
      rw [hmul] at hrel
      rcases (expCov_eq_expCov_iff z₁ ((k₂ : ℂ) * tauTilde w + z₂)).mp hrel with ⟨k₁, hk₁⟩
      exact ⟨k₁, k₂, by linear_combination hk₁⟩

end ArchimedeanHeightPairing.NonHolder.AppendixB
