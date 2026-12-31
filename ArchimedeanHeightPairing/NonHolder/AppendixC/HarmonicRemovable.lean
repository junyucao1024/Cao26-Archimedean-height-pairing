module

public import ArchimedeanHeightPairing.NonHolder.Core
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
noncomputable section

/-!
# Bounded Birkhoff sums and the removable singularity theorem
-/

set_option autoImplicit false

namespace ArchimedeanHeightPairing.NonHolder.AppendixC

open ArchimedeanHeightPairing.NonHolder.Core InnerProductSpace Metric Set Filter
open scoped ContDiff Real Topology

/-! ## Part 1: Tate's Birkhoff-Sum Telescoping Bound -/

/-- Telescoping Birkhoff-sum bound: if `u (proj y) = f y + φ (T₀.symm y) - φ y` on fibers over
`S`, with `|f| ≤ M` globally and `φ` bounded on each fiber `proj ⁻¹' {s}`, then `|u s| ≤ M`. -/
theorem tate_birkhoff_bound {Y : Type*} (proj : Y → ℂ) (T₀ : Y ≃ Y) (S : Set ℂ)
    (f φ : Y → ℝ) (u : ℂ → ℝ) (M : ℝ)
    (hproj : ∀ y : Y, proj (T₀ y) = proj y)
    (hsurj : ∀ s ∈ S, ∃ y : Y, proj y = s)
    (hf : ∀ y : Y, |f y| ≤ M)
    (hφ : ∀ s ∈ S, ∃ B_s : ℝ, ∀ y : Y, proj y = s → |φ y| ≤ B_s)
    (hcob : ∀ y : Y, proj y ∈ S → u (proj y) = f y + φ (T₀.symm y) - φ y) :
    ∀ s ∈ S, |u s| ≤ M := by
  have hproj_symm : ∀ y : Y, proj (T₀.symm y) = proj y := fun y => by
    have := hproj (T₀.symm y)
    simpa using this.symm
  have hproj_iter : ∀ (n : ℕ) (y : Y), proj (T₀.symm^[n] y) = proj y := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply', hproj_symm, ih]
  intro s hs
  obtain ⟨y₀, hy₀⟩ := hsurj s hs
  obtain ⟨B_s, hB_s⟩ := hφ s hs
  have htele : ∀ k : ℕ,
      (k : ℝ) * u s =
        (∑ i ∈ Finset.range k, f (T₀.symm^[i] y₀)) + φ (T₀.symm^[k] y₀) - φ y₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ih]
      have hmem : proj (T₀.symm^[k] y₀) = s := by rw [hproj_iter, hy₀]
      have hc := hcob (T₀.symm^[k] y₀) (hmem ▸ hs)
      rw [hmem] at hc
      rw [Function.iterate_succ_apply', hc]
      ring
  have hbound : ∀ k : ℕ, (k : ℝ) * |u s| ≤ (k : ℝ) * M + 2 * max B_s 0 := by
    intro k
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    calc (k : ℝ) * |u s|
        = |(k : ℝ) * u s| := by rw [abs_mul, abs_of_nonneg hk0]
      _ = |(∑ i ∈ Finset.range k, f (T₀.symm^[i] y₀)) + (φ (T₀.symm^[k] y₀) - φ y₀)| := by
          rw [htele k]; ring_nf
      _ ≤ |∑ i ∈ Finset.range k, f (T₀.symm^[i] y₀)| + |φ (T₀.symm^[k] y₀) - φ y₀| :=
          abs_add_le _ _
      _ ≤ (∑ i ∈ Finset.range k, |f (T₀.symm^[i] y₀)|) +
            (|φ (T₀.symm^[k] y₀)| + |φ y₀|) := by
          gcongr
          · exact Finset.abs_sum_le_sum_abs _ _
          · exact abs_sub _ _
      _ ≤ (∑ _i ∈ Finset.range k, M) + (max B_s 0 + max B_s 0) := by
          gcongr with i _
          · exact hf _
          · exact le_trans (hB_s _ (by rw [hproj_iter, hy₀])) (le_max_left _ _)
          · exact le_trans (hB_s _ hy₀) (le_max_left _ _)
      _ = (k : ℝ) * M + 2 * max B_s 0 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  by_contra hlt
  push Not at hlt
  set δ : ℝ := |u s| - M
  have hδ : 0 < δ := sub_pos.mpr hlt
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * max B_s 0 / δ)
  have hk_mul : 2 * max B_s 0 < (k : ℝ) * δ := by
    have := (div_lt_iff₀ hδ).mp hk
    linarith
  have hbk := hbound k
  have : (k : ℝ) * δ ≤ 2 * max B_s 0 := by
    simp only [δ]
    linarith
  linarith

/-! ## Part 2: 2D Punctured-Disk Bounded Harmonic Removable Singularity -/

section CauchyRealPartEstimate

/-- Cauchy derivative estimate from a bound on the real part: if `F : ℂ → ℂ` is holomorphic on
`ball s R'` with `0 < R < R'` and `|(F z).re| ≤ M` on `sphere s R`, then `‖deriv F s‖ ≤ 2 * M / R`. -/
private lemma norm_deriv_le_of_re_bound {s : ℂ} {R R' M : ℝ} {F : ℂ → ℂ}
    (hR : 0 < R) (hRR' : R < R')
    (hF : DifferentiableOn ℂ F (ball s R'))
    (hre : ∀ z ∈ sphere s R, |(F z).re| ≤ M) :
    ‖deriv F s‖ ≤ 2 * M / R := by
  have hcb : closedBall s R ⊆ ball s R' := closedBall_subset_ball hRR'
  -- Step 1: Cauchy derivative formula written as a [0, 2π] interval integral.
  have hcauchy :=
    Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
      isOpen_ball hcb hF (mem_ball_self hR)
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI_ne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hI1 :
      (2 * (Real.pi : ℂ) * (R : ℂ)) * deriv F s =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-((θ : ℂ) * Complex.I)) * F (circleMap s R θ) := by
    have hrew :
        (∮ z in C(s, R), ((z - s) ^ 2)⁻¹ • F z) =
          (Complex.I / (R : ℂ)) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (-((θ : ℂ) * Complex.I)) * F (circleMap s R θ) := by
      rw [circleIntegral, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hexp_ne : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      simp only [deriv_circleMap, circleMap, smul_eq_mul, add_sub_cancel_left, zero_add]
      rw [Complex.exp_neg]
      field_simp [hR_ne, hexp_ne]
    rw [← hcauchy, smul_eq_mul, hrew]
    field_simp [hR_ne, hpi_ne, hI_ne]
  -- Step 2: Cauchy integral theorem gives ∫₀^{2π} exp(-iθ) * conj(F(s + R e^{iθ})) dθ = 0.
  have hzero_cint : (∮ z in C(s, R), F z) = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le
      Set.countable_empty (hF.continuousOn.mono hcb)
      (fun z hz => hF.differentiableAt (isOpen_ball.mem_nhds (ball_subset_closedBall.trans hcb hz.1)))
  have hzero_pos :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((θ : ℂ) * Complex.I) * F (circleMap s R θ)) = 0 := by
    have hfac :
        (∮ z in C(s, R), F z) =
          ((R : ℂ) * Complex.I) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp ((θ : ℂ) * Complex.I) * F (circleMap s R θ) := by
      rw [circleIntegral, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [deriv_circleMap, circleMap, smul_eq_mul, zero_add]
      ring
    rw [hfac] at hzero_cint
    exact (mul_eq_zero.mp hzero_cint).resolve_left (mul_ne_zero hR_ne hI_ne)
  have hcont_pos : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I) * F (circleMap s R θ)) := by
    have hF_circ : Continuous (fun θ : ℝ => F (circleMap s R θ)) :=
      (hF.continuousOn.mono (sphere_subset_closedBall.trans hcb)).comp_continuous
        (continuous_circleMap s R) (fun θ => circleMap_mem_sphere s hR.le θ)
    exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal).mul continuous_const)).mul hF_circ
  have hI2 :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-((θ : ℂ) * Complex.I)) * (starRingEnd ℂ) (F (circleMap s R θ))) = 0 := by
    have hconj_int :=
      Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
        (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
        (hcont_pos.intervalIntegrable 0 (2 * Real.pi))
    have h0 : Complex.conjCLE.toContinuousLinearMap (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp ((θ : ℂ) * Complex.I) * F (circleMap s R θ)) = 0 := by
      rw [hzero_pos, map_zero]
    rw [← hconj_int] at h0
    convert h0 using 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul,
      ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal]
    congr 2
    ring
  -- Step 3: Add I1 and I2 to isolate 2 * Re(F).
  have hcont1 : Continuous (fun θ : ℝ =>
      Complex.exp (-((θ : ℂ) * Complex.I)) * F (circleMap s R θ)) := by
    have hF_circ : Continuous (fun θ : ℝ => F (circleMap s R θ)) :=
      (hF.continuousOn.mono (sphere_subset_closedBall.trans hcb)).comp_continuous
        (continuous_circleMap s R) (fun θ => circleMap_mem_sphere s hR.le θ)
    exact (Complex.continuous_exp.comp
      (((Complex.continuous_ofReal).mul continuous_const).neg)).mul hF_circ
  have hcont2 : Continuous (fun θ : ℝ =>
      Complex.exp (-((θ : ℂ) * Complex.I)) * (starRingEnd ℂ) (F (circleMap s R θ))) := by
    have hF_circ : Continuous (fun θ : ℝ => F (circleMap s R θ)) :=
      (hF.continuousOn.mono (sphere_subset_closedBall.trans hcb)).comp_continuous
        (continuous_circleMap s R) (fun θ => circleMap_mem_sphere s hR.le θ)
    exact (Complex.continuous_exp.comp
      (((Complex.continuous_ofReal).mul continuous_const).neg)).mul
      (Complex.continuous_conj.comp hF_circ)
  have hsum :
      (2 * (Real.pi : ℂ) * (R : ℂ)) * deriv F s =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-((θ : ℂ) * Complex.I)) * (2 * ((F (circleMap s R θ)).re : ℂ)) := by
    calc (2 * (Real.pi : ℂ) * (R : ℂ)) * deriv F s
        = (∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (-((θ : ℂ) * Complex.I)) * F (circleMap s R θ)) +
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (-((θ : ℂ) * Complex.I)) * (starRingEnd ℂ) (F (circleMap s R θ))) := by
            rw [hI1, hI2, add_zero]
      _ = ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (Complex.exp (-((θ : ℂ) * Complex.I)) * F (circleMap s R θ) +
             Complex.exp (-((θ : ℂ) * Complex.I)) * (starRingEnd ℂ) (F (circleMap s R θ))) :=
            (intervalIntegral.integral_add (hcont1.intervalIntegrable _ _)
              (hcont2.intervalIntegrable _ _)).symm
      _ = ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (-((θ : ℂ) * Complex.I)) * (2 * ((F (circleMap s R θ)).re : ℂ)) := by
            refine intervalIntegral.integral_congr fun θ _ => ?_
            rw [← mul_add, Complex.add_conj]
            push_cast
            ring
  -- Step 4: Bound the norm of the integral by 4π M and divide by 2π R.
  have hnorm_int :
      ‖(2 * (Real.pi : ℂ) * (R : ℂ)) * deriv F s‖ ≤ (2 * M) * |2 * Real.pi - 0| := by
    rw [hsum]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
    have hexp_norm : ‖Complex.exp (-((θ : ℂ) * Complex.I))‖ = 1 := by
      rw [Complex.norm_exp]
      simp [Complex.mul_re, Complex.I_re, Complex.I_im]
    rw [norm_mul, hexp_norm, one_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs]
    have hmem : circleMap s R θ ∈ sphere s R := circleMap_mem_sphere s hR.le θ
    linarith [hre _ hmem]
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hlhs : ‖(2 * (Real.pi : ℂ) * (R : ℂ)) * deriv F s‖ = (2 * Real.pi * R) * ‖deriv F s‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hpi_pos.le, Real.norm_of_nonneg hR.le]
  rw [hlhs, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hnorm_int
  rw [le_div_iff₀ hR]
  nlinarith

end CauchyRealPartEstimate

/-- **2D Punctured-Disk Bounded Harmonic Removable Singularity**:
If `h : ℂ → ℝ` is harmonic on `puncturedDisk ε` (`ε > 0`) and bounded (`|h s| ≤ M`), then
there exists `h₀ : ℂ → ℝ` which is harmonic and `C^∞` on `openDisk ε`, agrees with `h` on
`puncturedDisk ε`, and is unique on `openDisk ε`. -/
theorem harmonic_removable_singularity {ε M : ℝ} {h : ℂ → ℝ}
    (hε : 0 < ε) (hh : HarmonicOnNhd h (puncturedDisk ε))
    (hM_bound : ∀ s ∈ puncturedDisk ε, |h s| ≤ M) :
    ∃ h₀ : ℂ → ℝ,
      HarmonicOnNhd h₀ (openDisk ε) ∧
      ContDiffOn ℝ ∞ h₀ (openDisk ε) ∧
      (∀ s ∈ puncturedDisk ε, h₀ s = h s) ∧
      (∀ h₁ : ℂ → ℝ, HarmonicOnNhd h₁ (openDisk ε) →
        (∀ s ∈ puncturedDisk ε, h₁ s = h s) → Set.EqOn h₁ h₀ (openDisk ε)) := by
  have hM : 0 ≤ M := by
    have hhalf : ((ε / 2 : ℝ) : ℂ) ∈ puncturedDisk ε := by
      simp only [mem_puncturedDisk, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ ε / 2),
        ne_eq, Complex.ofReal_eq_zero]
      exact ⟨by linarith, by linarith⟩
    exact le_trans (abs_nonneg _) (hM_bound _ hhalf)
  -- Complex gradient g(z) = ∂_x h(z) - i ∂_y h(z), holomorphic on puncturedDisk ε.
  let g : ℂ → ℂ := fun z => (fderiv ℝ h z 1 : ℂ) - Complex.I * (fderiv ℝ h z Complex.I : ℂ)
  have hg_diff : DifferentiableOn ℂ g (puncturedDisk ε) := fun z hz =>
    (HarmonicAt.differentiableAt_complex_partial (hh z hz)).differentiableWithinAt
  -- Bound ‖z * g z‖ ≤ 4 * M on puncturedDisk (ε / 2).
  have hzg_bound : ∀ z ∈ puncturedDisk (ε / 2), ‖z * g z‖ ≤ 4 * M := by
    intro z hz
    have hz_norm_lt : ‖z‖ < ε / 2 := (mem_puncturedDisk.mp hz).1
    have hz_ne : z ≠ 0 := hz.2
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    let R : ℝ := ‖z‖ / 2
    let R' : ℝ := (3 / 4 : ℝ) * ‖z‖
    have hR : 0 < R := by positivity
    have hRR' : R < R' := by simp only [R, R']; linarith
    have hball_sub : ball z R' ⊆ puncturedDisk ε := by
      intro w hw
      have hdist : ‖w - z‖ < R' := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      rw [mem_puncturedDisk]
      refine ⟨?_, ?_⟩
      · have h1 : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
          simpa [sub_add_cancel] using norm_add_le (w - z) z
        simp only [R'] at hdist
        linarith
      · intro hw0
        rw [hw0, zero_sub, norm_neg] at hdist
        simp only [R'] at hdist
        linarith
    obtain ⟨F, hF_an, hF_re⟩ :=
      InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (hh.mono hball_sub)
    have hF_diff : DifferentiableOn ℂ F (ball z R') := hF_an.differentiableOn
    have hgz_eq : g z = deriv F z := by
      have hFz : DifferentiableAt ℂ F z :=
        hF_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (lt_trans hR hRR')))
      have hev : (fun w => (F w).re) =ᶠ[𝓝 z] h := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (lt_trans hR hRR'))] with w hw
        exact hF_re hw
      have hdf : fderiv ℝ h z = Complex.reCLM.comp ((fderiv ℂ F z).restrictScalars ℝ) := by
        rw [← hev.fderiv_eq]
        exact (Complex.reCLM.hasFDerivAt.comp z (hFz.hasFDerivAt.restrictScalars ℝ)).fderiv
      have h1 : fderiv ℝ h z 1 = (deriv F z).re := by
        rw [hdf]
        simp [hFz.hasDerivAt.hasFDerivAt.fderiv]
      have hI : fderiv ℝ h z Complex.I = -(deriv F z).im := by
        rw [hdf]
        simp [hFz.hasDerivAt.hasFDerivAt.fderiv]
      apply Complex.ext <;> simp [g, h1, hI]
    have hre_sphere : ∀ w ∈ sphere z R, |(F w).re| ≤ M := by
      intro w hw
      have hw_ball : w ∈ ball z R' := sphere_subset_ball hRR' hw
      have hrew : (F w).re = h w := hF_re hw_ball
      rw [hrew]
      exact hM_bound w (hball_sub hw_ball)
    have hdg_le : ‖deriv F z‖ ≤ 2 * M / R :=
      norm_deriv_le_of_re_bound hR hRR' hF_diff hre_sphere
    rw [norm_mul, hgz_eq]
    calc ‖z‖ * ‖deriv F z‖ ≤ ‖z‖ * (2 * M / (‖z‖ / 2)) := by gcongr
      _ = 4 * M := by field_simp [ne_of_gt hz_pos]; ring
  -- Apply Riemann's removable singularity theorem to z ↦ z * g z on openDisk (ε / 2).
  let G : ℂ → ℂ := Function.update (fun z => z * g z) 0 (limUnder (𝓝[≠] 0) (fun z => z * g z))
  have hG_half : DifferentiableOn ℂ G (openDisk (ε / 2)) := by
    refine Complex.differentiableOn_update_limUnder_of_bddAbove
      (isOpen_ball.mem_nhds (zero_mem_openDisk (half_pos hε))) ?_ ?_
    · exact (differentiableOn_id.mul (hg_diff.mono (puncturedDisk_mono (by linarith))))
    · refine ⟨4 * M, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact hzg_bound z hz
  have hG_diff : DifferentiableOn ℂ G (openDisk ε) := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      exact (hG_half.differentiableAt (isOpen_ball.mem_nhds (zero_mem_openDisk (half_pos hε)))).differentiableWithinAt
    · have hmem : z ∈ puncturedDisk ε := ⟨hz, hz0⟩
      have hopen : IsOpen (puncturedDisk ε) := isOpen_ball.sdiff isClosed_singleton
      have hev : G =ᶠ[𝓝 z] (fun w => w * g w) := by
        filter_upwards [hopen.mem_nhds hmem] with w hw
        exact Function.update_of_ne hw.2 _ _
      have hd : DifferentiableAt ℂ (fun w => w * g w) z :=
        differentiableAt_id.mul (hg_diff.differentiableAt (hopen.mem_nhds hmem))
      exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
  -- Separate principal part c₀ / z and holomorphic remainder dslope G 0 on openDisk ε.
  have hdslope_diff : DifferentiableOn ℂ (dslope G 0) (openDisk ε) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (zero_mem_openDisk hε))).mpr hG_diff
  obtain ⟨F, hF_deriv⟩ := hdslope_diff.isExactOn_ball
  have hF_diff : DifferentiableOn ℂ F (openDisk ε) :=
    fun z hz => (hF_deriv z hz).differentiableAt.differentiableWithinAt
  let c₀ : ℂ := G 0
  let φ : ℂ → ℝ := fun z => h z - (F z).re
  -- Compute fderiv ℝ φ z v = ((c₀ / z) * v).re on puncturedDisk ε.
  have hφ_fderiv : ∀ z ∈ puncturedDisk ε, ∀ v : ℂ,
      fderiv ℝ φ z v = ((c₀ / z) * v).re := by
    intro z hz v
    have hhz : DifferentiableAt ℝ h z := (hh z hz).1.differentiableAt (by simp)
    have hFz : DifferentiableAt ℂ F z := (hF_deriv z hz.1).differentiableAt
    have hFre : HasFDerivAt (fun w => (F w).re)
        (Complex.reCLM.comp ((fderiv ℂ F z).restrictScalars ℝ)) z :=
      Complex.reCLM.hasFDerivAt.comp z (hFz.hasFDerivAt.restrictScalars ℝ)
    have hφ_at : HasFDerivAt φ
        (fderiv ℝ h z - Complex.reCLM.comp ((fderiv ℂ F z).restrictScalars ℝ)) z :=
      hhz.hasFDerivAt.sub hFre
    have hgz : g z = c₀ / z + deriv F z := by
      have hG_eq : G z = z * g z := Function.update_of_ne hz.2 _ _
      have hds : z * dslope G 0 z = G z - G 0 := by
        simpa [sub_zero, smul_eq_mul] using sub_smul_dslope G 0 z
      have hder : deriv F z = dslope G 0 z := (hF_deriv z hz.1).deriv
      rw [hder]
      have hz_ne : z ≠ 0 := hz.2
      have hmul : z * (c₀ / z + dslope G 0 z) = z * g z := by
        rw [mul_add, mul_div_cancel₀ _ hz_ne, hds, hG_eq]
        simp [c₀]
      exact mul_left_cancel₀ hz_ne hmul.symm
    have h1 : fderiv ℝ φ z 1 = (c₀ / z).re := by
      rw [hφ_at.fderiv]
      simp only [sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_restrictScalars', Complex.reCLM_apply,
        hFz.hasDerivAt.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul, one_mul]
      have hre := congrArg Complex.re hgz
      simp only [g, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Complex.add_re] at hre
      linarith
    have hI : fderiv ℝ φ z Complex.I = -(c₀ / z).im := by
      rw [hφ_at.fderiv]
      simp only [sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_restrictScalars', Complex.reCLM_apply,
        hFz.hasDerivAt.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul]
      have him := congrArg Complex.im hgz
      simp only [g, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_sub, Complex.add_im] at him
      have hmulI : (Complex.I * deriv F z).re = -(deriv F z).im := by
        simp [Complex.mul_re]
      rw [hmulI]
      linarith
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, h1, hI]
    simp only [smul_eq_mul, Complex.mul_re]
    ring
  -- Circle integration: φ(r e^{iθ}) + c₀.im * θ = φ(r), hence c₀.im = 0 and φ is radial.
  have hcircle : ∀ r : ℝ, 0 < r → r < ε → ∀ θ : ℝ,
      φ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) + c₀.im * θ = φ (r : ℂ) := by
    intro r hr hrε
    let γ : ℝ → ℂ := fun θ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hγ_mem : ∀ θ : ℝ, γ θ ∈ puncturedDisk ε := fun θ => by
      have hnorm : ‖γ θ‖ = r := by
        simp only [γ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp,
          Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
          Complex.I_im, mul_one, sub_self, Real.exp_zero, mul_one]
      rw [mem_puncturedDisk]
      refine ⟨by rw [hnorm]; exact hrε, ?_⟩
      intro h0
      rw [h0, norm_zero] at hnorm
      linarith
    have hγ_deriv : ∀ θ : ℝ, HasDerivAt γ (Complex.I * γ θ) θ := fun θ => by
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.I) Complex.I θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
      have h2 := h1.cexp.const_mul (r : ℂ)
      convert h2 using 1
      simp only [γ]; ring
    have hderiv_zero : ∀ θ : ℝ, HasDerivAt (fun x : ℝ => φ (γ x) + c₀.im * x) 0 θ := fun θ => by
      have hφ_diff : DifferentiableAt ℝ φ (γ θ) :=
        ((hh (γ θ) (hγ_mem θ)).1.differentiableAt (by simp)).sub
          (Complex.reCLM.differentiableAt.comp (γ θ)
            ((hF_deriv (γ θ) (hγ_mem θ).1).differentiableAt.restrictScalars ℝ))
      have hcomp : HasDerivAt (fun x : ℝ => φ (γ x))
          (fderiv ℝ φ (γ θ) (Complex.I * γ θ)) θ :=
        hφ_diff.hasFDerivAt.comp_hasDerivAt θ (hγ_deriv θ)
      have hval : fderiv ℝ φ (γ θ) (Complex.I * γ θ) = -c₀.im := by
        rw [hφ_fderiv (γ θ) (hγ_mem θ) (Complex.I * γ θ)]
        have hne : γ θ ≠ 0 := (hγ_mem θ).2
        have hmul : (c₀ / γ θ) * (Complex.I * γ θ) = c₀ * Complex.I := by
          field_simp [hne]
        rw [hmul]
        simp [Complex.mul_re]
      rw [hval] at hcomp
      have hlin : HasDerivAt (fun x : ℝ => c₀.im * x) c₀.im θ := by
        simpa using (hasDerivAt_id θ).const_mul c₀.im
      simpa using hcomp.fun_add hlin
    intro θ
    have hconst := is_const_of_deriv_eq_zero
      (fun x => (hderiv_zero x).differentiableAt)
      (fun x => (hderiv_zero x).deriv) θ 0
    simpa [γ] using hconst
  have hc₀_im : c₀.im = 0 := by
    have h2pi := hcircle (ε / 2) (half_pos hε) (by linarith) (2 * Real.pi)
    have hexp2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      push_cast
      exact Complex.exp_two_pi_mul_I
    rw [hexp2pi, mul_one] at h2pi
    have hmul0 : c₀.im * (2 * Real.pi) = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_right (by positivity)
  -- Ray integration: φ(t) - c₀.re * log t is constant on (0, ε).
  have hray : ∀ t : ℝ, 0 < t → t < ε →
      φ (t : ℂ) - c₀.re * Real.log t = φ ((ε / 2 : ℝ) : ℂ) - c₀.re * Real.log (ε / 2) := by
    let ψ : ℝ → ℝ := fun t => φ (t : ℂ) - c₀.re * Real.log t
    have hψ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) ε, HasDerivAt ψ 0 t := by
      intro t ht
      have ht_mem : (t : ℂ) ∈ puncturedDisk ε := by
        simp only [mem_puncturedDisk, Complex.norm_real, Real.norm_of_nonneg ht.1.le, ne_eq,
          Complex.ofReal_eq_zero]
        exact ⟨ht.2, ne_of_gt ht.1⟩
      have hφ_diff : DifferentiableAt ℝ φ (t : ℂ) :=
        ((hh (t : ℂ) ht_mem).1.differentiableAt (by simp)).sub
          (Complex.reCLM.differentiableAt.comp (t : ℂ)
            ((hF_deriv (t : ℂ) ht_mem.1).differentiableAt.restrictScalars ℝ))
      have h1 : HasDerivAt (fun x : ℝ => φ (x : ℂ)) (fderiv ℝ φ (t : ℂ) 1) t :=
        hφ_diff.hasFDerivAt.comp_hasDerivAt t (Complex.ofRealCLM.hasDerivAt (x := t))
      have hval : fderiv ℝ φ (t : ℂ) 1 = c₀.re / t := by
        rw [hφ_fderiv (t : ℂ) ht_mem 1, mul_one, div_eq_mul_inv,
          show ((t : ℂ)⁻¹) = ((t⁻¹ : ℝ) : ℂ) by simp, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
      rw [hval] at h1
      have h2 : HasDerivAt (fun x : ℝ => c₀.re * Real.log x) (c₀.re / t) t := by
        simpa [div_eq_mul_inv] using (Real.hasDerivAt_log (ne_of_gt ht.1)).const_mul c₀.re
      simpa [ψ] using h1.fun_sub h2
    intro t ht0 htε
    exact (convex_Ioo (0 : ℝ) ε).is_const_of_fderivWithin_eq_zero
      (fun x hx => (hψ_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt hx) (hψ_deriv x hx).differentiableAt]
        ext
        simp [(hψ_deriv x hx).hasFDerivAt.fderiv])
      ⟨ht0, htε⟩ ⟨half_pos hε, by linarith⟩
  -- Boundedness of φ on (0, ε/2] forces c₀.re = 0.
  have hc₀_re : c₀.re = 0 := by
    have hF_cb : closedBall (0 : ℂ) (ε / 2) ⊆ openDisk ε :=
      closedBall_subset_ball (by linarith)
    obtain ⟨M_F, hM_F⟩ := (isCompact_closedBall (0 : ℂ) (ε / 2)).exists_bound_of_continuousOn
      (hF_diff.continuousOn.mono hF_cb)
    let C₀ : ℝ := φ ((ε / 2 : ℝ) : ℂ) - c₀.re * Real.log (ε / 2)
    by_contra hne
    have habs_pos : 0 < |c₀.re| := abs_pos.mpr hne
    let A : ℝ := (M + max M_F 0 + |C₀|) / |c₀.re| + 1
    have hA_pos : 0 < A := by positivity
    let t : ℝ := min (ε / 2) (Real.exp (-A))
    have ht_pos : 0 < t := lt_min (half_pos hε) (Real.exp_pos _)
    have ht_le_half : t ≤ ε / 2 := min_le_left _ _
    have ht_lt_ε : t < ε := by linarith
    have hlog_le : Real.log t ≤ -A := by
      calc Real.log t ≤ Real.log (Real.exp (-A)) :=
            Real.log_le_log ht_pos (min_le_right _ _)
        _ = -A := Real.log_exp _
    have ht_mem : (t : ℂ) ∈ puncturedDisk ε := by
      simp only [mem_puncturedDisk, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, ne_eq,
        Complex.ofReal_eq_zero]
      exact ⟨ht_lt_ε, ne_of_gt ht_pos⟩
    have ht_cb : (t : ℂ) ∈ closedBall (0 : ℂ) (ε / 2) := by
      simp [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg ht_pos.le, ht_le_half]
    have hφ_le : |φ (t : ℂ)| ≤ M + max M_F 0 := by
      have h1 : |h (t : ℂ)| ≤ M := hM_bound _ ht_mem
      have h2 : |(F (t : ℂ)).re| ≤ max M_F 0 :=
        le_trans (le_trans (Complex.abs_re_le_norm _) (hM_F _ ht_cb)) (le_max_left _ _)
      calc |φ (t : ℂ)| = |h (t : ℂ) - (F (t : ℂ)).re| := rfl
        _ ≤ |h (t : ℂ)| + |(F (t : ℂ)).re| := abs_sub _ _
        _ ≤ M + max M_F 0 := add_le_add h1 h2
    have hray_t : φ (t : ℂ) = c₀.re * Real.log t + C₀ := by
      have := hray t ht_pos ht_lt_ε
      linarith
    have hbig : M + max M_F 0 + |C₀| < |c₀.re * Real.log t| := by
      rw [abs_mul]
      have hlog_abs : A ≤ |Real.log t| := by
        rw [abs_of_neg (by linarith)]
        linarith
      calc M + max M_F 0 + |C₀|
          < |c₀.re| * A := by
            simp only [A]
            rw [mul_add, mul_div_cancel₀ _ (ne_of_gt habs_pos), mul_one]
            linarith
        _ ≤ |c₀.re| * |Real.log t| := by gcongr
    have htri : |c₀.re * Real.log t| - |C₀| ≤ |c₀.re * Real.log t + C₀| := by
      have := abs_sub_abs_le_abs_sub (c₀.re * Real.log t + C₀) C₀
      simpa [add_sub_cancel_right] using abs_add_le (c₀.re * Real.log t + C₀) (-C₀)
    linarith [hray_t ▸ hφ_le]
  -- Conclude φ is constant on puncturedDisk ε.
  let C : ℝ := φ ((ε / 2 : ℝ) : ℂ)
  have hφ_const : ∀ z ∈ puncturedDisk ε, φ z = C := by
    intro z hz
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz.2
    have hnorm_lt : ‖z‖ < ε := (mem_puncturedDisk.mp hz).1
    have hpolar : (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z :=
      Complex.norm_mul_exp_arg_mul_I z
    have h1 := hcircle ‖z‖ hnorm_pos hnorm_lt (Complex.arg z)
    rw [hpolar, hc₀_im, zero_mul, add_zero] at h1
    have h2 := hray ‖z‖ hnorm_pos hnorm_lt
    simp only [hc₀_re, zero_mul, sub_zero] at h2
    exact h1.trans h2
  -- Define h₀(z) = (F z).re + C and verify all properties.
  refine ⟨fun z => (F z).re + C, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hFan : AnalyticAt ℂ F z := (hF_diff.analyticOnNhd isOpen_ball) z hz
    exact hFan.harmonicAt_re.add (harmonicAt_const C)
  · have hF_smooth : ContDiffOn ℝ ∞ F (openDisk ε) := (hF_diff.contDiffOn isOpen_ball).restrict_scalars ℝ
    exact (Complex.reCLM.contDiff.comp_contDiffOn hF_smooth).add contDiffOn_const
  · intro s hs
    have := hφ_const s hs
    simp only [φ] at this
    linarith
  · intro h₁ hh₁ h₁eq s hs
    by_cases hs0 : s = 0
    · subst hs0
      have hcont₁ : ContinuousAt h₁ 0 := (hh₁ 0 hs).1.continuousAt
      have hcont₀ : ContinuousAt (fun z => (F z).re + C) 0 :=
        ((Complex.reCLM.continuous.comp_continuousOn hF_diff.continuousOn).add
          continuousOn_const).continuousAt (isOpen_ball.mem_nhds hs)
      have hev : h₁ =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => (F z).re + C) := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hs)] with z hz1 hz2
        have hmem : z ∈ puncturedDisk ε := ⟨hz2, hz1⟩
        rw [h₁eq z hmem]
        have := hφ_const z hmem
        simp only [φ] at this
        linarith
      exact tendsto_nhds_unique (hcont₁.tendsto.mono_left nhdsWithin_le_nhds)
        ((hcont₀.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
    · have hmem : s ∈ puncturedDisk ε := ⟨hs, hs0⟩
      rw [h₁eq s hmem]
      have := hφ_const s hmem
      simp only [φ] at this
      linarith

def TateAndHarmonicExtensionStepProp : Prop :=
  (∀ {Y : Type} (proj : Y → ℂ) (T₀ : Y ≃ Y) (S : Set ℂ) (f φ : Y → ℝ) (u : ℂ → ℝ) (M : ℝ),
    (∀ y : Y, proj (T₀ y) = proj y) → (∀ s ∈ S, ∃ y : Y, proj y = s) → (∀ y : Y, |f y| ≤ M) →
    (∀ s ∈ S, ∃ B_s : ℝ, ∀ y : Y, proj y = s → |φ y| ≤ B_s) →
    (∀ y : Y, proj y ∈ S → u (proj y) = f y + φ (T₀.symm y) - φ y) → ∀ s ∈ S, |u s| ≤ M) ∧
  (∀ (ε : ℝ) (h : ℂ → ℝ) (M : ℝ),
    0 < ε → HarmonicOnNhd h (puncturedDisk ε) → (∀ s ∈ puncturedDisk ε, |h s| ≤ M) →
      ∃ h₀ : ℂ → ℝ,
        HarmonicOnNhd h₀ (openDisk ε) ∧
        ContDiffOn ℝ ∞ h₀ (openDisk ε) ∧
        (∀ s ∈ puncturedDisk ε, h₀ s = h s) ∧
        (∀ h₁ : ℂ → ℝ, HarmonicOnNhd h₁ (openDisk ε) →
          (∀ s ∈ puncturedDisk ε, h₁ s = h s) → Set.EqOn h₁ h₀ (openDisk ε)))

/-- Main theorem of `HarmonicRemovable.lean`: proof of `TateAndHarmonicExtensionStepProp`. -/
theorem tateAndHarmonicExtensionStep_proof : TateAndHarmonicExtensionStepProp :=
  ⟨fun proj T₀ S f φ u M hproj hsurj hf hφ hcob =>
      tate_birkhoff_bound proj T₀ S f φ u M hproj hsurj hf hφ hcob,
   fun _ε _h _M hε hh hM => harmonic_removable_singularity hε hh hM⟩

end ArchimedeanHeightPairing.NonHolder.AppendixC
