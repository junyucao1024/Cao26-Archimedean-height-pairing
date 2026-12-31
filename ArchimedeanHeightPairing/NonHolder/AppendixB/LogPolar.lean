module

public import ArchimedeanHeightPairing.NonHolder.AppendixB.Potential1D
public import ArchimedeanHeightPairing.NonHolder.Modulus
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

@[expose] public section
noncomputable section

/-!
# The radial Laplacian and the polar pairing integral
-/

set_option autoImplicit false

namespace ArchimedeanHeightPairing.NonHolder.AppendixB

open ArchimedeanHeightPairing.NonHolder.Core
open MeasureTheory Set Filter Metric
open scoped ContDiff Real Topology

section RadialAndLogPolarLaplacian

/-- Complex exponential in log-polar coordinates `E(x, θ) = exp(x + i θ) ∈ ℂ*`. -/
noncomputable def logPolar (x θ : ℝ) : ℂ :=
  Complex.exp ((x : ℂ) + (θ : ℂ) * Complex.I)

lemma logPolar_ne_zero (x θ : ℝ) : logPolar x θ ≠ 0 :=
  Complex.exp_ne_zero _

private lemma norm_logPolar (x θ : ℝ) : ‖logPolar x θ‖ = Real.exp x := by
  rw [logPolar, Complex.norm_exp]
  simp

lemma log_norm_logPolar (x θ : ℝ) : Real.log ‖logPolar x θ‖ = x := by
  rw [norm_logPolar, Real.log_exp]

private lemma logPolar_add_two_pi (x θ : ℝ) :
    logPolar x (θ + 2 * Real.pi) = logPolar x θ := by
  unfold logPolar
  have h1 : (x : ℂ) + ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
      ((x : ℂ) + (θ : ℂ) * Complex.I) + 2 * (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma polarCoord_symm_eq_logPolar {r θ : ℝ} (hr : 0 < r) :
    (Complex.polarCoord.symm (r, θ) : ℂ) = logPolar (Real.log r) θ := by
  rw [Complex.polarCoord_symm_apply, logPolar, Complex.exp_add, ← Complex.ofReal_exp,
    Real.exp_log hr, Complex.exp_mul_I]
  simp [Complex.ofReal_cos, Complex.ofReal_sin]

/-- For `ζ ∈ cStar`, `Real.log ‖ζ‖ = (1/2) * Real.log (ζ.re^2 + ζ.im^2)` is `C^∞`. -/
lemma contDiffOn_log_norm_cStar : ContDiffOn ℝ ∞ (fun ζ : ℂ => Real.log ‖ζ‖) cStar := by
  have hopen : IsOpen cStar := isOpen_ne
  intro ζ hζ
  have hnorm_sq : ∀ w : ℂ, Real.log ‖w‖ = (1 / 2 : ℝ) * Real.log (w.re ^ 2 + w.im ^ 2) := by
    intro w
    have hsq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [hsq, Real.log_pow]
    push_cast
    ring
  have hpos : ζ.re ^ 2 + ζ.im ^ 2 ≠ 0 := by
    have hsq : ζ.re ^ 2 + ζ.im ^ 2 = ‖ζ‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hsq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hζ)
  have hpoly : ContDiffAt ℝ ∞ (fun w : ℂ => w.re ^ 2 + w.im ^ 2) ζ :=
    ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).contDiffAt
  have hlog : ContDiffAt ℝ ∞ (fun w : ℂ => (1 / 2 : ℝ) * Real.log (w.re ^ 2 + w.im ^ 2)) ζ :=
    contDiffAt_const.mul (hpoly.log hpos)
  have hfun : (fun w : ℂ => Real.log ‖w‖) =
      (fun w : ℂ => (1 / 2 : ℝ) * Real.log (w.re ^ 2 + w.im ^ 2)) := funext hnorm_sq
  rw [hfun]
  exact hlog.contDiffWithinAt

/-- Directional second derivative equals diagonal Fréchet Hessian for `C^2` functions on `ℂ`. -/
private lemma fderiv_fderiv_diag_eq_second_deriv {u : ℂ → ℝ} {ζ v : ℂ}
    (hu : ContDiffAt ℝ 2 u ζ) :
    fderiv ℝ (fderiv ℝ u) ζ v v = deriv (deriv (fun t : ℝ => u (ζ + (t : ℝ) • v))) 0 := by
  have hu_c1 : ContDiffAt ℝ 1 (fderiv ℝ u) ζ := hu.fderiv_right (m := 1) le_rfl
  have hdiff_ev : ∀ᶠ w in 𝓝 ζ, DifferentiableAt ℝ u w :=
    (hu.eventually (by simp)).mono (fun w hw => hw.differentiableAt (by simp))
  have hline_cont : Continuous (fun t : ℝ => ζ + (t : ℝ) • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hline_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ζ + (s : ℝ) • v) v t := by
    intro t
    have h := ((hasDerivAt_id' t).smul_const v).const_add ζ
    simpa using h
  have hderiv1_ev : deriv (fun s : ℝ => u (ζ + (s : ℝ) • v)) =ᶠ[𝓝 (0 : ℝ)]
      (fun s : ℝ => fderiv ℝ u (ζ + (s : ℝ) • v) v) := by
    have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ u (ζ + (s : ℝ) • v) :=
      hline_cont.continuousAt.eventually (by simpa using hdiff_ev)
    filter_upwards [hmem] with s hs
    exact (hs.hasFDerivAt.comp_hasDerivAt s (hline_deriv s)).deriv
  rw [hderiv1_ev.deriv.eq_of_nhds]
  have hf_at : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) ζ) (ζ + (0 : ℝ) • v) := by
    simpa using (hu_c1.differentiableAt one_ne_zero).hasFDerivAt
  have hcomp_df : HasDerivAt (fun s : ℝ => fderiv ℝ u (ζ + (s : ℝ) • v))
      (fderiv ℝ (fderiv ℝ u) ζ v) (0 : ℝ) :=
    hf_at.comp_hasDerivAt (0 : ℝ) (hline_deriv 0)
  have happ : HasDerivAt (fun s : ℝ => fderiv ℝ u (ζ + (s : ℝ) • v) v)
      (fderiv ℝ (fderiv ℝ u) ζ v v) (0 : ℝ) :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp_df
  exact happ.deriv.symm

/-- For smooth `f : ℝ → ℝ` and `ζ ∈ ℂ*`, `ddcDensity1D (f ∘ log ‖·‖) ζ = f''(log ‖ζ‖) / (4π ‖ζ‖²)`. -/
lemma ddcDensity1D_radial_log {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {ζ : ℂ} (hζ : ζ ∈ cStar) :
    ddcDensity1D (fun w : ℂ => f (Real.log ‖w‖)) ζ =
      deriv (deriv f) (Real.log ‖ζ‖) / (4 * Real.pi * ‖ζ‖ ^ 2) := by
  let φ : ℂ → ℝ := fun w => f (Real.log ‖w‖)
  have hφ_cinf : ContDiffOn ℝ ∞ φ cStar := hf.comp_contDiffOn contDiffOn_log_norm_cStar
  have hφ_c2 : ContDiffAt ℝ 2 φ ζ :=
    (hφ_cinf.contDiffAt (isOpen_ne.mem_nhds hζ)).of_le (by simp)
  set x : ℝ := ζ.re
  set y : ℝ := ζ.im
  set r2 : ℝ := x ^ 2 + y ^ 2
  have hr2_eq : r2 = ‖ζ‖ ^ 2 := by
    dsimp only [r2, x, y]
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hr2_pos : 0 < r2 := by rw [hr2_eq]; exact sq_pos_of_pos (norm_pos_iff.mpr hζ)
  -- Helper: second derivative at 0 of t ↦ f ((1/2) * log ((a + t)^2 + b^2))
  have h1D : ∀ (a b : ℝ), 0 < a ^ 2 + b ^ 2 →
      deriv (deriv (fun t : ℝ => f ((1 / 2 : ℝ) * Real.log ((a + t) ^ 2 + b ^ 2)))) 0 =
        deriv (deriv f) ((1 / 2 : ℝ) * Real.log (a ^ 2 + b ^ 2)) * (a ^ 2 / (a ^ 2 + b ^ 2) ^ 2) +
          deriv f ((1 / 2 : ℝ) * Real.log (a ^ 2 + b ^ 2)) *
            (((a ^ 2 + b ^ 2) - 2 * a ^ 2) / (a ^ 2 + b ^ 2) ^ 2) := by
    intro a b hab
    let q : ℝ → ℝ := fun t => (a + t) ^ 2 + b ^ 2
    let g : ℝ → ℝ := fun t => (1 / 2 : ℝ) * Real.log (q t)
    have hq_pos_ev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < q t := by
      have hq_cont : ContinuousAt q 0 :=
        (((continuousAt_const.add continuousAt_id).pow 2).add continuousAt_const)
      exact hq_cont.eventually (Ioi_mem_nhds (by simpa [q] using hab))
    have hq_deriv : ∀ t : ℝ, HasDerivAt q (2 * (a + t)) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => a + s) 1 t := (hasDerivAt_id' t).const_add a
      have h2 := (h1.pow 2).add_const (b ^ 2)
      simpa [q] using h2
    have hg_deriv : ∀ t : ℝ, q t ≠ 0 → HasDerivAt g ((a + t) / q t) t := by
      intro t hqt
      have h1 := ((hq_deriv t).log hqt).const_mul (1 / 2 : ℝ)
      have hval : (1 / 2 : ℝ) * (2 * (a + t) / q t) = (a + t) / q t := by ring
      rw [← hval]
      exact h1
    have hderiv1_ev : deriv (fun t : ℝ => f (g t)) =ᶠ[𝓝 (0 : ℝ)]
        (fun t : ℝ => deriv f (g t) * ((a + t) / q t)) := by
      filter_upwards [hq_pos_ev] with t ht
      have hf_at : HasDerivAt f (deriv f (g t)) (g t) :=
        (hf.differentiable (by simp)).differentiableAt.hasDerivAt
      exact (hf_at.comp t (hg_deriv t ht.ne')).deriv
    rw [hderiv1_ev.deriv.eq_of_nhds]
    have hq0 : q 0 = a ^ 2 + b ^ 2 := by simp [q]
    have hq0_ne : q 0 ≠ 0 := by rw [hq0]; exact hab.ne'
    have hdf_cinf : ContDiff ℝ ∞ (deriv f) := by
      rw [contDiff_infty]
      intro n
      exact (contDiff_succ_iff_deriv.mp (hf.of_le (by simp) : ContDiff ℝ ((n : WithTop ℕ∞) + 1) f)).2.2
    have hdf_at : HasDerivAt (deriv f) (deriv (deriv f) (g 0)) (g 0) :=
      (hdf_cinf.differentiable (by simp)).differentiableAt.hasDerivAt
    have hd_comp : HasDerivAt (fun t : ℝ => deriv f (g t))
        (deriv (deriv f) (g 0) * ((a + 0) / q 0)) 0 :=
      hdf_at.comp 0 (hg_deriv 0 hq0_ne)
    have hd_rat : HasDerivAt (fun t : ℝ => (a + t) / q t)
        ((1 * q 0 - (a + 0) * (2 * (a + 0))) / (q 0) ^ 2) 0 := by
      have hnum : HasDerivAt (fun t : ℝ => a + t) 1 0 := (hasDerivAt_id' 0).const_add a
      exact hnum.div (hq_deriv 0) hq0_ne
    have hprod : HasDerivAt (fun t : ℝ => deriv f (g t) * ((a + t) / q t))
        (deriv (deriv f) (g 0) * ((a + 0) / q 0) * ((a + 0) / q 0) +
          deriv f (g 0) * ((1 * q 0 - (a + 0) * (2 * (a + 0))) / (q 0) ^ 2)) 0 :=
      hd_comp.mul hd_rat
    rw [hprod.deriv, hq0]
    have hg0 : g 0 = (1 / 2 : ℝ) * Real.log (a ^ 2 + b ^ 2) := by simp [g, q]
    rw [hg0]
    field_simp [hab.ne']
    ring
  have hlog_eq : (1 / 2 : ℝ) * Real.log (x ^ 2 + y ^ 2) = Real.log ‖ζ‖ := by
    rw [show x ^ 2 + y ^ 2 = ‖ζ‖ ^ 2 from hr2_eq, Real.log_pow]
    push_cast; ring
  have hlog_eq' : (1 / 2 : ℝ) * Real.log (y ^ 2 + x ^ 2) = Real.log ‖ζ‖ := by
    rw [add_comm]; exact hlog_eq
  have hx_eq : (fun t : ℝ => φ (ζ + (t : ℝ) • (1 : ℂ))) =
      (fun t : ℝ => f ((1 / 2 : ℝ) * Real.log ((x + t) ^ 2 + y ^ 2))) := by
    funext t
    dsimp only [φ]
    congr 1
    have hre : (ζ + (t : ℝ) • (1 : ℂ)).re = x + t := by simp [x]
    have him : (ζ + (t : ℝ) • (1 : ℂ)).im = y := by simp [y]
    have hsq : ‖ζ + (t : ℝ) • (1 : ℂ)‖ ^ 2 = (x + t) ^ 2 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
    rw [← hsq, Real.log_pow]
    push_cast; ring
  have hy_eq : (fun t : ℝ => φ (ζ + (t : ℝ) • Complex.I)) =
      (fun t : ℝ => f ((1 / 2 : ℝ) * Real.log ((y + t) ^ 2 + x ^ 2))) := by
    funext t
    dsimp only [φ]
    congr 1
    have hre : (ζ + (t : ℝ) • Complex.I).re = x := by simp [x]
    have him : (ζ + (t : ℝ) • Complex.I).im = y + t := by simp [y]
    have hsq : ‖ζ + (t : ℝ) • Complex.I‖ ^ 2 = (y + t) ^ 2 + x ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
    rw [← hsq, Real.log_pow]
    push_cast; ring
  have h1 := fderiv_fderiv_diag_eq_second_deriv (v := (1 : ℂ)) hφ_c2
  have h2 := fderiv_fderiv_diag_eq_second_deriv (v := Complex.I) hφ_c2
  rw [hx_eq] at h1
  rw [hy_eq] at h2
  have h1_val := h1D x y hr2_pos
  have h2_val := h1D y x (by rw [add_comm]; exact hr2_pos)
  unfold ddcDensity1D planarLaplacian
  rw [h1, h2, h1_val, h2_val, hlog_eq, hlog_eq']
  have hcomm : y ^ 2 + x ^ 2 = x ^ 2 + y ^ 2 := add_comm _ _
  have hr2_eq' : x ^ 2 + y ^ 2 = ‖ζ‖ ^ 2 := hr2_eq
  rw [hcomm, hr2_eq']
  have hnorm_ne : ‖ζ‖ ≠ 0 := norm_ne_zero_iff.mpr hζ
  field_simp [hnorm_ne, Real.pi_ne_zero]
  linear_combination (deriv (deriv f) (Real.log ‖ζ‖) - 2 * deriv f (Real.log ‖ζ‖)) * hr2_eq'

/-- Bilinear rotation identity: for ANY `ℝ`-bilinear form `H : ℂ →L[ℝ] ℂ →L[ℝ] ℝ` and any `ζ : ℂ`,
`H ζ ζ + H (I * ζ) (I * ζ) = ‖ζ‖² * (H 1 1 + H I I)`. -/
private lemma clm_bilinear_rot_sum (H : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (ζ : ℂ) :
    H ζ ζ + H (Complex.I * ζ) (Complex.I * ζ) = ‖ζ‖ ^ 2 * (H 1 1 + H Complex.I Complex.I) := by
  set a : ℝ := ζ.re
  set b : ℝ := ζ.im
  have hζ : ζ = a • (1 : ℂ) + b • Complex.I := by
    apply Complex.ext <;> simp [a, b]
  have hIζ : Complex.I * ζ = (-b) • (1 : ℂ) + a • Complex.I := by
    apply Complex.ext <;> simp [a, b]
  have hsq : a ^ 2 + b ^ 2 = ‖ζ‖ ^ 2 := by
    dsimp only [a, b]
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [← hsq]
  conv_lhs => rw [hIζ, hζ]
  simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Shift-invariance of the `[-π, π]` integral of a continuous `2π`-periodic function. -/
private lemma intervalIntegral_add_of_periodic_two_pi {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_per : ∀ θ : ℝ, g (θ + 2 * Real.pi) = g θ) (α : ℝ) :
    (∫ θ in (-Real.pi)..(Real.pi), g (θ + α)) = ∫ θ in (-Real.pi)..(Real.pi), g θ := by
  let F : ℝ → ℝ := fun t => ∫ θ in (-Real.pi + t)..(Real.pi + t), g θ
  have hF_deriv0 : ∀ t : ℝ, HasDerivAt F 0 t := by
    intro t
    have hsplit : ∀ s : ℝ, F s = (∫ θ in (0 : ℝ)..(Real.pi + s), g θ) -
        ∫ θ in (0 : ℝ)..(-Real.pi + s), g θ := by
      intro s
      have h := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := volume) 0 (-Real.pi + s))
        (hg_cont.intervalIntegrable (μ := volume) (-Real.pi + s) (Real.pi + s))
      linarith
    have hfun : F = fun s => (∫ θ in (0 : ℝ)..(Real.pi + s), g θ) -
        ∫ θ in (0 : ℝ)..(-Real.pi + s), g θ := funext hsplit
    rw [hfun]
    have hd1 : HasDerivAt (fun s : ℝ => ∫ θ in (0 : ℝ)..(Real.pi + s), g θ) (g (Real.pi + t)) t := by
      have hbase := intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable (μ := volume) 0 (Real.pi + t))
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 (Real.pi + t)))
        hg_cont.continuousAt
      have hcomp : HasDerivAt (fun s : ℝ => ∫ θ in (0 : ℝ)..(Real.pi + s), g θ)
          (g (Real.pi + t) * 1) t :=
        hbase.comp t ((hasDerivAt_id' t).const_add Real.pi)
      rwa [mul_one] at hcomp
    have hd2 : HasDerivAt (fun s : ℝ => ∫ θ in (0 : ℝ)..(-Real.pi + s), g θ)
        (g (-Real.pi + t)) t := by
      have hbase := intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable (μ := volume) 0 (-Real.pi + t))
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 (-Real.pi + t)))
        hg_cont.continuousAt
      have hcomp : HasDerivAt (fun s : ℝ => ∫ θ in (0 : ℝ)..(-Real.pi + s), g θ)
          (g (-Real.pi + t) * 1) t :=
        hbase.comp t ((hasDerivAt_id' t).const_add (-Real.pi))
      rwa [mul_one] at hcomp
    have hper : g (Real.pi + t) = g (-Real.pi + t) := by
      have : Real.pi + t = (-Real.pi + t) + 2 * Real.pi := by ring
      rw [this, hg_per]
    have hsub := hd1.sub hd2
    rw [hper, sub_self] at hsub
    exact hsub
  have hconst := is_const_of_deriv_eq_zero (fun t => (hF_deriv0 t).differentiableAt)
    (fun t => (hF_deriv0 t).deriv) α 0
  have hcomp := intervalIntegral.integral_comp_add_right g α (a := -Real.pi) (b := Real.pi)
  rw [hcomp]
  simpa [F] using hconst

/-- First and second derivatives of the circle average `x ↦ ∫_{-π}^π u(e^{x+iθ}) dθ`,
showing `U''(x) = 0` whenever `u` is smooth and harmonic on `ℂ*`. -/
private lemma circleAvg_affine_of_harmonic {u : ℂ → ℝ}
    (hu_cinf : ContDiffOn ℝ ∞ u cStar)
    (hu_harm : ∀ ζ ∈ cStar, ddcDensity1D u ζ = 0) :
    ∃ c₁ c₀ : ℝ, ∀ x : ℝ, (∫ θ in (-Real.pi)..(Real.pi), u (logPolar x θ)) = c₁ * x + c₀ := by
  let U : ℝ → ℝ := fun x => ∫ θ in (-Real.pi)..(Real.pi), u (logPolar x θ)
  let U' : ℝ → ℝ := fun x =>
    ∫ θ in (-Real.pi)..(Real.pi), fderiv ℝ u (logPolar x θ) (logPolar x θ)
  let U'' : ℝ → ℝ := fun x =>
    ∫ θ in (-Real.pi)..(Real.pi),
      (fderiv ℝ (fderiv ℝ u) (logPolar x θ) (logPolar x θ) (logPolar x θ) +
        fderiv ℝ u (logPolar x θ) (logPolar x θ))
  have hlp_cont : Continuous (fun p : ℝ × ℝ => logPolar p.1 p.2) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  have hlp_x : ∀ (t θ : ℝ), HasDerivAt (fun r : ℝ => logPolar r θ) (logPolar t θ) t := by
    intro t θ
    have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) + (θ : ℂ) * Complex.I) 1 t :=
      (Complex.ofRealCLM.hasDerivAt (x := t)).add_const _
    simpa [logPolar] using h1.cexp
  have hlp_θ : ∀ (x φ : ℝ), HasDerivAt (fun ψ : ℝ => logPolar x ψ) (Complex.I * logPolar x φ) φ := by
    intro x φ
    have h1 : HasDerivAt (fun ψ : ℝ => (x : ℂ) + (ψ : ℂ) * Complex.I) Complex.I φ := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := φ)).mul_const Complex.I).const_add (x : ℂ)
    simpa [logPolar, mul_comm] using h1.cexp
  have hu_c2 : ContDiffOn ℝ 2 u cStar := hu_cinf.of_le (by simp)
  have hu_c3 : ContDiffOn ℝ 3 u cStar := hu_cinf.of_le (by simp)
  have hu_f1_cont : ContinuousOn (fderiv ℝ u) cStar := fun ζ hζ =>
    ((hu_c2.contDiffAt (isOpen_ne.mem_nhds hζ)).fderiv_right (m := 1) le_rfl).continuousAt.continuousWithinAt
  have hu_f2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ u)) cStar := fun ζ hζ =>
    (((hu_c3.contDiffAt (isOpen_ne.mem_nhds hζ)).fderiv_right (m := 2) le_rfl).fderiv_right
      (m := 1) le_rfl).continuousAt.continuousWithinAt
  have hU_deriv1 : ∀ x : ℝ, HasDerivAt U (U' x) x := by
    intro x
    let F : ℝ → ℝ → ℝ := fun r θ => u (logPolar r θ)
    let F' : ℝ → ℝ → ℝ := fun r θ => fderiv ℝ u (logPolar r θ) (logPolar r θ)
    have hF_cont : Continuous (Function.uncurry F) :=
      hu_cinf.continuousOn.comp_continuous hlp_cont (fun p => logPolar_ne_zero p.1 p.2)
    have hF'_cont : Continuous (Function.uncurry F') :=
      (hu_f1_cont.comp_continuous hlp_cont (fun p => logPolar_ne_zero p.1 p.2)).clm_apply hlp_cont
    have hK_comp : IsCompact (Set.Icc (x - 1) (x + 1) ×ˢ Set.Icc (-Real.pi) Real.pi) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn hF'_cont.continuousOn
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (bound := fun _ : ℝ => B)
      (Ioo_mem_nhds (sub_lt_self x zero_lt_one) (lt_add_of_pos_right x zero_lt_one))
      (Filter.Eventually.of_forall (fun r =>
        (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable))
      ((hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun θ hθ r hr => ?_))
      intervalIntegrable_const
      (Filter.Eventually.of_forall (fun θ _ r _ => ?_))).2
    · have hθ_Icc : θ ∈ Set.Icc (-Real.pi) Real.pi := by
        rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
        exact ⟨hθ.1.le, hθ.2⟩
      exact hB (r, θ) ⟨⟨hr.1.le, hr.2.le⟩, hθ_Icc⟩
    · have hu_at : HasFDerivAt u (fderiv ℝ u (logPolar r θ)) (logPolar r θ) :=
        ((hu_c2.contDiffAt (isOpen_ne.mem_nhds (logPolar_ne_zero r θ))).differentiableAt
          (by simp)).hasFDerivAt
      exact hu_at.comp_hasDerivAt r (hlp_x r θ)
  have hU_deriv2 : ∀ x : ℝ, HasDerivAt U' (U'' x) x := by
    intro x
    let F : ℝ → ℝ → ℝ := fun r θ => fderiv ℝ u (logPolar r θ) (logPolar r θ)
    let F' : ℝ → ℝ → ℝ := fun r θ =>
      fderiv ℝ (fderiv ℝ u) (logPolar r θ) (logPolar r θ) (logPolar r θ) +
        fderiv ℝ u (logPolar r θ) (logPolar r θ)
    have h1_cont : Continuous (fun p : ℝ × ℝ => fderiv ℝ u (logPolar p.1 p.2)) :=
      hu_f1_cont.comp_continuous hlp_cont (fun p => logPolar_ne_zero p.1 p.2)
    have h2_cont : Continuous (fun p : ℝ × ℝ => fderiv ℝ (fderiv ℝ u) (logPolar p.1 p.2)) :=
      hu_f2_cont.comp_continuous hlp_cont (fun p => logPolar_ne_zero p.1 p.2)
    have hF_cont : Continuous (Function.uncurry F) := h1_cont.clm_apply hlp_cont
    have hF'_cont : Continuous (Function.uncurry F') :=
      ((h2_cont.clm_apply hlp_cont).clm_apply hlp_cont).add hF_cont
    have hK_comp : IsCompact (Set.Icc (x - 1) (x + 1) ×ˢ Set.Icc (-Real.pi) Real.pi) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn hF'_cont.continuousOn
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (bound := fun _ : ℝ => B)
      (Ioo_mem_nhds (sub_lt_self x zero_lt_one) (lt_add_of_pos_right x zero_lt_one))
      (Filter.Eventually.of_forall (fun r =>
        (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable))
      ((hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun θ hθ r hr => ?_))
      intervalIntegrable_const
      (Filter.Eventually.of_forall (fun θ _ r _ => ?_))).2
    · have hθ_Icc : θ ∈ Set.Icc (-Real.pi) Real.pi := by
        rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
        exact ⟨hθ.1.le, hθ.2⟩
      exact hB (r, θ) ⟨⟨hr.1.le, hr.2.le⟩, hθ_Icc⟩
    · have hdf_at : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) (logPolar r θ))
          (logPolar r θ) :=
        (((hu_c2.contDiffAt (isOpen_ne.mem_nhds (logPolar_ne_zero r θ))).fderiv_right
          (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
      have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ u (logPolar t θ))
          (fderiv ℝ (fderiv ℝ u) (logPolar r θ) (logPolar r θ)) r :=
        hdf_at.comp_hasDerivAt r (hlp_x r θ)
      exact h1.clm_apply (hlp_x r θ)
  have hU''_zero : ∀ x : ℝ, U'' x = 0 := by
    intro x
    let G : ℝ → ℝ := fun θ => fderiv ℝ u (logPolar x θ) (Complex.I * logPolar x θ)
    have hG_deriv : ∀ θ : ℝ, HasDerivAt G
        (-(fderiv ℝ (fderiv ℝ u) (logPolar x θ) (logPolar x θ) (logPolar x θ) +
            fderiv ℝ u (logPolar x θ) (logPolar x θ))) θ := by
      intro θ
      have hpl0 : planarLaplacian u (logPolar x θ) = 0 := by
        have h := hu_harm (logPolar x θ) (logPolar_ne_zero x θ)
        unfold ddcDensity1D at h
        have hc : (1 / (4 * Real.pi)) ≠ 0 := by positivity
        exact (mul_eq_zero.mp h).resolve_left hc
      have hbil := clm_bilinear_rot_sum (fderiv ℝ (fderiv ℝ u) (logPolar x θ)) (logPolar x θ)
      have hsum0 :
          fderiv ℝ (fderiv ℝ u) (logPolar x θ) (logPolar x θ) (logPolar x θ) +
            fderiv ℝ (fderiv ℝ u) (logPolar x θ) (Complex.I * logPolar x θ)
              (Complex.I * logPolar x θ) = 0 := by
        rw [hbil]
        change ‖logPolar x θ‖ ^ 2 * planarLaplacian u (logPolar x θ) = 0
        rw [hpl0, mul_zero]
      have hdf_at := (((hu_c2.contDiffAt (isOpen_ne.mem_nhds (logPolar_ne_zero x θ))).fderiv_right
        (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
      have hv : HasDerivAt (fun φ : ℝ => Complex.I * logPolar x φ) (-logPolar x θ) θ := by
        have h := (hlp_θ x θ).const_mul Complex.I
        have hval : Complex.I * (Complex.I * logPolar x θ) = -logPolar x θ := by
          rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
        rwa [hval] at h
      have hG_at : HasDerivAt G
          (fderiv ℝ (fderiv ℝ u) (logPolar x θ) (Complex.I * logPolar x θ)
              (Complex.I * logPolar x θ) -
            fderiv ℝ u (logPolar x θ) (logPolar x θ)) θ := by
        simpa [G, map_neg, sub_eq_add_neg] using
          (hdf_at.comp_hasDerivAt θ (hlp_θ x θ)).clm_apply hv
      have heq :
          fderiv ℝ (fderiv ℝ u) (logPolar x θ) (Complex.I * logPolar x θ)
              (Complex.I * logPolar x θ) - fderiv ℝ u (logPolar x θ) (logPolar x θ) =
          -(fderiv ℝ (fderiv ℝ u) (logPolar x θ) (logPolar x θ) (logPolar x θ) +
            fderiv ℝ u (logPolar x θ) (logPolar x θ)) := by linarith
      rwa [heq] at hG_at
    have hcont_int : Continuous (fun θ : ℝ =>
        -(fderiv ℝ (fderiv ℝ u) (logPolar x θ) (logPolar x θ) (logPolar x θ) +
          fderiv ℝ u (logPolar x θ) (logPolar x θ))) := by
      have hlp_x_cont : Continuous (fun θ : ℝ => logPolar x θ) :=
        hlp_cont.comp (continuous_const.prodMk continuous_id)
      have h1 := (hu_f1_cont.comp_continuous hlp_x_cont (fun θ => logPolar_ne_zero x θ)).clm_apply
        hlp_x_cont
      have h2 := ((hu_f2_cont.comp_continuous hlp_x_cont (fun θ => logPolar_ne_zero x θ)).clm_apply
        hlp_x_cont).clm_apply hlp_x_cont
      exact (h2.add h1).neg
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ => hG_deriv θ) (hcont_int.intervalIntegrable (-Real.pi) Real.pi)
    have hG_per : G Real.pi = G (-Real.pi) := by
      dsimp only [G]
      have hpi : Real.pi = -Real.pi + 2 * Real.pi := by ring
      conv_lhs => rw [hpi, logPolar_add_two_pi]
    rw [hG_per, sub_self, intervalIntegral.integral_neg, neg_eq_zero] at hftc
    exact hftc
  have hU'_const : ∀ x : ℝ, U' x = U' 0 := fun x =>
    is_const_of_deriv_eq_zero (fun t => (hU_deriv2 t).differentiableAt)
      (fun t => by rw [(hU_deriv2 t).deriv, hU''_zero t]) x 0
  refine ⟨U' 0, U 0, fun x => ?_⟩
  let V : ℝ → ℝ := fun t => U t - U' 0 * t
  have hV_deriv : ∀ t : ℝ, HasDerivAt V 0 t := by
    intro t
    have h1 : HasDerivAt U (U' 0) t := hU'_const t ▸ hU_deriv1 t
    have h2 : HasDerivAt (fun r : ℝ => U' 0 * r) (U' 0) t := by
      have h := (hasDerivAt_id' t).const_mul (U' 0)
      rwa [mul_one] at h
    have hsub : HasDerivAt V (U' 0 - U' 0) t := h1.sub h2
    rwa [sub_self] at hsub
  have hV_const := is_const_of_deriv_eq_zero (fun t => (hV_deriv t).differentiableAt)
    (fun t => (hV_deriv t).deriv) x 0
  dsimp only [V] at hV_const
  show U x = U' 0 * x + U 0
  linarith

/-- If `u` is `C^∞` on `ℂ*`, harmonic (`ddcDensity1D u = 0`), and `s^n`-invariant for `0 < ‖s‖ < 1`,
then its circle average `x ↦ ∫_{-π}^{π} u(e^{x + i θ}) dθ` is CONSTANT on `ℝ`. -/
lemma circleAvg_const_of_harmonic_invariant {n : ℕ} {s : ℂ} {u : ℂ → ℝ}
    (hn : 1 ≤ n) (hs_ne : s ≠ 0) (hs_lt : ‖s‖ < 1)
    (hu_cinf : ContDiffOn ℝ ∞ u cStar)
    (hu_inv : ∀ ζ ∈ cStar, u (s ^ n * ζ) = u ζ)
    (hu_harm : ∀ ζ ∈ cStar, ddcDensity1D u ζ = 0) :
    ∃ C₀ : ℝ, ∀ x : ℝ, (∫ θ in (-Real.pi)..(Real.pi), u (logPolar x θ)) = C₀ := by
  obtain ⟨c₁, c₀, hU_aff⟩ := circleAvg_affine_of_harmonic hu_cinf hu_harm
  set L : ℝ := (n : ℝ) * Real.log (‖s‖⁻¹)
  have hL_pos : 0 < L := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hinv_gt1 : 1 < ‖s‖⁻¹ := (one_lt_inv₀ (norm_pos_iff.mpr hs_ne)).mpr hs_lt
    exact mul_pos hn_pos (Real.log_pos hinv_gt1)
  have hlp_cont : Continuous (fun p : ℝ × ℝ => logPolar p.1 p.2) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  have hU_per :
      (∫ θ in (-Real.pi)..(Real.pi), u (logPolar (-L) θ)) =
        ∫ θ in (-Real.pi)..(Real.pi), u (logPolar 0 θ) := by
    set α : ℝ := Complex.arg (s ^ n)
    have hsn_norm : ‖s ^ n‖ = Real.exp (-L) := by
      rw [norm_pow]
      dsimp only [L]
      rw [Real.log_inv, mul_neg, neg_neg, mul_comm (n : ℝ), Real.exp_mul,
        Real.exp_log (norm_pos_iff.mpr hs_ne), Real.rpow_natCast]
    have hsn_eq : s ^ n = logPolar (-L) α := by
      have hpolar := Complex.norm_mul_exp_arg_mul_I (s ^ n)
      rw [← hpolar, hsn_norm, logPolar, Complex.exp_add, Complex.ofReal_exp]
    have hmul_eq : ∀ θ : ℝ, s ^ n * logPolar 0 θ = logPolar (-L) (θ + α) := by
      intro θ
      rw [hsn_eq, logPolar, logPolar, logPolar, ← Complex.exp_add]
      congr 1
      push_cast; ring
    have hrew : (∫ θ in (-Real.pi)..(Real.pi), u (logPolar 0 θ)) =
        ∫ θ in (-Real.pi)..(Real.pi), u (logPolar (-L) (θ + α)) := by
      congr 1
      funext θ
      rw [← hu_inv (logPolar 0 θ) (logPolar_ne_zero 0 θ), hmul_eq θ]
    rw [hrew]
    symm
    refine intervalIntegral_add_of_periodic_two_pi (g := fun θ => u (logPolar (-L) θ))
      ?_ (fun θ => by rw [logPolar_add_two_pi]) α
    exact hu_cinf.continuousOn.comp_continuous
      (hlp_cont.comp (continuous_const.prodMk continuous_id)) (fun θ => logPolar_ne_zero (-L) θ)
  have hc1_zero : c₁ = 0 := by
    have h1 := hU_aff (-L)
    have h0 := hU_aff 0
    nlinarith
  refine ⟨c₀, fun x => ?_⟩
  rw [hU_aff x, hc1_zero, zero_mul, zero_add]

end RadialAndLogPolarLaplacian

section PolarPairingFormula

/-- Master polar-coordinate reduction on `ℂ`: for any continuous `F : ℂ → ℝ` on `ℂ*`,
`IsZeroMeanBumpOn r₁ r₂ b` (`1 < r₁ < r₂`), and measurable set `S ⊆ cStar` containing
`annulus r₁ r₂`,
`∫_S F(ζ) * b(log ‖ζ‖) / (4π ‖ζ‖²) = (1/(4π)) ∫_{log r₁}^{log r₂} (∫_{-π}^π F(e^{x+iθ}) dθ) b(x) dx`. -/
lemma polar_pairing_integral_eq {r₁ r₂ : ℝ} {F : ℂ → ℝ} {b : ℝ → ℝ} {S : Set ℂ}
    (hr₁ : 1 < r₁) (hr : r₁ < r₂) (hF_cont : ContinuousOn F cStar)
    (hb : IsZeroMeanBumpOn r₁ r₂ b)
    (hAnn_sub : annulus r₁ r₂ ⊆ S) :
    (∫ ζ in S, F ζ * (b (Real.log ‖ζ‖) / (4 * Real.pi * ‖ζ‖ ^ 2))) =
      (1 / (4 * Real.pi)) *
        ∫ x in (Real.log r₁)..(Real.log r₂),
          (∫ θ in (-Real.pi)..(Real.pi), F (logPolar x θ)) * b x := by
  have hr₁_pos : 0 < r₁ := by linarith
  have hlog_lt : Real.log r₁ < Real.log r₂ := Real.log_lt_log hr₁_pos hr
  let g : ℂ → ℝ := fun ζ => F ζ * (b (Real.log ‖ζ‖) / (4 * Real.pi * ‖ζ‖ ^ 2))
  have hg_zero_outside : ∀ ζ : ℂ, ζ ∉ annulus r₁ r₂ → g ζ = 0 := by
    intro ζ hζ
    dsimp only [g]
    by_cases hζ0 : ζ = 0
    · simp [hζ0]
    · have hnorm_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
      have hb0 : b (Real.log ‖ζ‖) = 0 := by
        by_cases hle : ‖ζ‖ ≤ r₁
        · exact zeroMeanBump_eq_zero_of_le_log_r₁ hb (Real.log_le_log hnorm_pos hle)
        · push Not at hle
          have hge : r₂ ≤ ‖ζ‖ := by
            by_contra hlt
            push Not at hlt
            exact hζ ⟨hle, hlt⟩
          exact zeroMeanBump_eq_zero_of_ge_log_r₂ hb (Real.log_le_log (by linarith) hge)
      simp [hb0]
  -- Step 1: Replace domain S with full plane ℂ via indicator of annulus r₁ r₂
  have hS_eq_full : (∫ ζ in S, g ζ) = ∫ ζ : ℂ, g ζ := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun ζ hζ => ?_)
    exact hg_zero_outside ζ (fun hmem => hζ (hAnn_sub hmem))
  rw [hS_eq_full, ← Complex.integral_comp_polarCoord_symm g]
  -- Step 2: Restrict polarCoord.target = Ioi 0 × Ioo (-π) π to Ioo r₁ r₂ × Ioo (-π) π
  have hbox_sub : Set.Ioo r₁ r₂ ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
    rw [polarCoord_target]
    rintro ⟨r, θ⟩ ⟨hr_mem, hθ_mem⟩
    exact ⟨lt_trans hr₁_pos hr_mem.1, hθ_mem⟩
  have hpol_restrict :
      (∫ p in polarCoord.target, p.1 • g (Complex.polarCoord.symm p)) =
        ∫ p in Set.Ioo r₁ r₂ ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1 • g (Complex.polarCoord.symm p) := by
    rw [← integral_indicator polarCoord.open_target.measurableSet,
      ← integral_indicator (isOpen_Ioo.prod isOpen_Ioo).measurableSet]
    congr 1
    funext ⟨r, θ⟩
    by_cases hmem : (r, θ) ∈ Set.Ioo r₁ r₂ ×ˢ Set.Ioo (-Real.pi) Real.pi
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hbox_sub hmem)]
    · rw [Set.indicator_of_notMem hmem]
      by_cases ht : (r, θ) ∈ polarCoord.target
      · rw [Set.indicator_of_mem ht]
        rw [polarCoord_target] at ht
        have hr_pos : 0 < r := ht.1
        have hnot_ann : (Complex.polarCoord.symm (r, θ) : ℂ) ∉ annulus r₁ r₂ := by
          rw [mem_annulus, Complex.norm_polarCoord_symm, abs_of_pos hr_pos]
          intro ⟨h1, h2⟩
          exact hmem ⟨⟨h1, h2⟩, ht.2⟩
        rw [hg_zero_outside _ hnot_ann, smul_zero]
      · rw [Set.indicator_of_notMem ht]
  rw [hpol_restrict]
  -- Step 3: Simplify integrand on Ioo r₁ r₂ × Ioo (-π) π and apply Fubini
  let H : ℝ × ℝ → ℝ := fun p =>
    (1 / (4 * Real.pi)) * (F (logPolar (Real.log p.1) p.2) * (b (Real.log p.1) * p.1⁻¹))
  have hcongr_box :
      (∫ p in Set.Ioo r₁ r₂ ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1 • g (Complex.polarCoord.symm p)) =
        ∫ p in Set.Ioo r₁ r₂ ×ˢ Set.Ioo (-Real.pi) Real.pi, H p := by
    refine setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet ?_
    rintro ⟨r, θ⟩ ⟨hr_mem, _⟩
    have hr_pos : 0 < r := lt_trans hr₁_pos hr_mem.1
    dsimp only [g, H]
    rw [polarCoord_symm_eq_logPolar hr_pos, norm_logPolar, Real.exp_log hr_pos, smul_eq_mul]
    field_simp [hr_pos.ne', Real.pi_ne_zero]
  rw [hcongr_box]
  have hH_cont : ContinuousOn H (Set.Icc r₁ r₂ ×ˢ Set.Icc (-Real.pi) Real.pi) := by
    have hlog_c : ContinuousOn (fun p : ℝ × ℝ => Real.log p.1)
        (Set.Icc r₁ r₂ ×ˢ Set.Icc (-Real.pi) Real.pi) :=
      ContinuousOn.log continuousOn_fst (fun p hp => (lt_of_lt_of_le hr₁_pos hp.1.1).ne')
    have hlp_c : ContinuousOn (fun p : ℝ × ℝ => logPolar (Real.log p.1) p.2)
        (Set.Icc r₁ r₂ ×ˢ Set.Icc (-Real.pi) Real.pi) :=
      Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn hlog_c).add
          ((Complex.continuous_ofReal.comp_continuousOn continuousOn_snd).mul continuousOn_const))
    have hF_c : ContinuousOn (fun p : ℝ × ℝ => F (logPolar (Real.log p.1) p.2))
        (Set.Icc r₁ r₂ ×ˢ Set.Icc (-Real.pi) Real.pi) :=
      hF_cont.comp hlp_c (fun p _ => logPolar_ne_zero _ _)
    have hb_c : ContinuousOn (fun p : ℝ × ℝ => b (Real.log p.1))
        (Set.Icc r₁ r₂ ×ˢ Set.Icc (-Real.pi) Real.pi) :=
      (zeroMeanBump_continuous hb).comp_continuousOn hlog_c
    have hinv_c : ContinuousOn (fun p : ℝ × ℝ => p.1⁻¹)
        (Set.Icc r₁ r₂ ×ˢ Set.Icc (-Real.pi) Real.pi) :=
      continuousOn_fst.inv₀ (fun p hp => (lt_of_lt_of_le hr₁_pos hp.1.1).ne')
    exact continuousOn_const.mul (hF_c.mul (hb_c.mul hinv_c))
  have hH_int : IntegrableOn H (Set.Ioo r₁ r₂ ×ˢ Set.Ioo (-Real.pi) Real.pi) volume :=
    (hH_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod H (by rwa [← Measure.volume_eq_prod])]
  have hIoo_r : ∀ f : ℝ → ℝ, (∫ r in Set.Ioo r₁ r₂, f r) = ∫ r in r₁..r₂, f r := fun f => by
    rw [intervalIntegral.integral_of_le hr.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hIoo_θ : ∀ f : ℝ → ℝ, (∫ θ in Set.Ioo (-Real.pi) Real.pi, f θ) =
      ∫ θ in (-Real.pi)..(Real.pi), f θ := fun f => by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hIoo_r]
  simp_rw [hIoo_θ, H, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  -- Step 4: Substitute r = exp x on [log r₁, log r₂]
  let avgF : ℝ → ℝ := fun x => ∫ θ in (-Real.pi)..(Real.pi), F (logPolar x θ)
  have havg_cont : Continuous avgF := by
    have hcomp : Continuous (fun p : ℝ × ℝ => F (logPolar p.1 p.2)) :=
      hF_cont.comp_continuous
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp continuous_fst).add
            ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)))
        (fun p => logPolar_ne_zero p.1 p.2)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hcomp (-Real.pi) Real.pi
  let G : ℝ → ℝ := fun r => avgF (Real.log r) * (b (Real.log r) * r⁻¹)
  have hG_cont : ContinuousOn G (Real.exp '' Set.uIcc (Real.log r₁) (Real.log r₂)) := by
    have hpos_on : ∀ r ∈ Real.exp '' Set.uIcc (Real.log r₁) (Real.log r₂), r ≠ 0 := by
      rintro r ⟨x, _, rfl⟩
      exact (Real.exp_pos x).ne'
    have hlog_c : ContinuousOn Real.log (Real.exp '' Set.uIcc (Real.log r₁) (Real.log r₂)) :=
      Real.continuousOn_log.mono (fun r hr => hpos_on r hr)
    exact (havg_cont.comp_continuousOn hlog_c).mul
      (((zeroMeanBump_continuous hb).comp_continuousOn hlog_c).mul
        (continuousOn_id.inv₀ hpos_on))
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (a := Real.log r₁) (b := Real.log r₂) (f := Real.exp) (f' := Real.exp) (g := G)
    (fun x _ => Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn hG_cont
  rw [Real.exp_log hr₁_pos, Real.exp_log (by linarith)] at hsub
  rw [← hsub]
  congr 1
  refine intervalIntegral.integral_congr (fun x _ => ?_)
  dsimp only [Function.comp_apply, G, avgF]
  rw [Real.log_exp]
  have hexp_ne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  field_simp [hexp_ne]

end PolarPairingFormula

end ArchimedeanHeightPairing.NonHolder.AppendixB
