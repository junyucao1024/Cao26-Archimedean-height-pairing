module

public import ArchimedeanHeightPairing.NonHolder.Core
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
noncomputable section

/-!
# Hölder estimates in regular and nodal coordinates
-/

set_option autoImplicit false

namespace ArchimedeanHeightPairing.NonHolder.AppendixC

open ArchimedeanHeightPairing.NonHolder.Core MeasureTheory Set Filter Metric
open scoped ContDiff Real Topology ENNReal

/-! ## Part 1: Submersion Fiber Integrals -/

section SubmersionFiber

/-- A smooth compactly supported function `ℂ × ℂ → ℝ` is globally Lipschitz. -/
private lemma exists_lipschitz_of_contDiff_hasCompactSupport {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ × ℂ → F}
    (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ p q : ℂ × ℂ, ‖f p - f q‖ ≤ L * ‖p - q‖ := by
  have hdf_cont : Continuous (fderiv ℝ f) :=
    (hf.continuous_fderiv (by simp))
  have hdf_supp : HasCompactSupport (fderiv ℝ f) := hsupp.fderiv ℝ
  obtain ⟨L₀, hL₀⟩ := hdf_supp.exists_bound_of_continuous hdf_cont
  let L : ℝ := max L₀ 0
  refine ⟨L, le_max_right _ _, fun p q => ?_⟩
  have hdiff : ∀ x ∈ (Set.univ : Set (ℂ × ℂ)), DifferentiableAt ℝ f x :=
    fun x _ => hf.differentiable (by simp) x
  have hbd : ∀ x ∈ (Set.univ : Set (ℂ × ℂ)), ‖fderiv ℝ f x‖ ≤ L :=
    fun x _ => le_trans (hL₀ x) (le_max_left _ _)
  have := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbd convex_univ (mem_univ q) (mem_univ p)
  simpa only [L] using this

/-- Smooth compactly supported submersion fiber integrals are `IsHolderNearZero` (in fact Lipschitz). -/
theorem submersion_fiber_integral_isHolderNearZero (χ : ℂ × ℂ → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hsupp : HasCompactSupport χ) :
    IsHolderNearZero (fun s : ℂ => ∫ z : ℂ, χ (s, z)) := by
  obtain ⟨L, hL0, hLip⟩ := exists_lipschitz_of_contDiff_hasCompactSupport hχ hsupp
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℂ × ℂ)
  let R' : ℝ := max R 1
  have hvanish : ∀ s z : ℂ, z ∉ closedBall (0 : ℂ) R' → χ (s, z) = 0 := by
    intro s z hz
    by_contra hne
    have hmem : (s, z) ∈ tsupport χ := subset_tsupport χ hne
    have hball : (s, z) ∈ closedBall (0 : ℂ × ℂ) R := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have hz_le : ‖z‖ ≤ R' := le_trans (le_trans (le_max_right ‖s‖ ‖z‖) hball) (le_max_left R 1)
    exact hz (by simp [Metric.mem_closedBall, dist_zero_right, hz_le])
  have hcb_meas : MeasurableSet (closedBall (0 : ℂ) R') := isClosed_closedBall.measurableSet
  have hcb_fin : volume (closedBall (0 : ℂ) R') < ⊤ := (isCompact_closedBall 0 R').measure_lt_top
  refine ⟨1, zero_lt_one, L * volume.real (closedBall (0 : ℂ) R'), 1,
    mul_nonneg hL0 ENNReal.toReal_nonneg, zero_lt_one, fun s₁ s₂ _ _ => ?_⟩
  rw [Real.rpow_one]
  have hint : ∀ s : ℂ, Integrable (fun z : ℂ => χ (s, z)) := fun s => by
    have hcont : Continuous (fun z : ℂ => χ (s, z)) :=
      hχ.continuous.comp (continuous_const.prodMk continuous_id)
    refine (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R')).integrable_of_forall_notMem_eq_zero ?_
    intro z hz
    exact hvanish s z hz
  have hsub_eq :
      (∫ z : ℂ, χ (s₁, z)) - (∫ z : ℂ, χ (s₂, z)) =
        ∫ z in closedBall (0 : ℂ) R', (χ (s₁, z) - χ (s₂, z)) := by
    rw [← integral_sub (hint s₁) (hint s₂)]
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [hvanish s₁ z hz, hvanish s₂ z hz, sub_self]
  rw [hsub_eq, ← Real.norm_eq_abs]
  have hpt : ∀ z ∈ closedBall (0 : ℂ) R', ‖χ (s₁, z) - χ (s₂, z)‖ ≤ L * ‖s₁ - s₂‖ := by
    intro z _
    have h1 := hLip (s₁, z) (s₂, z)
    have hnorm : ‖(s₁, z) - (s₂, z)‖ = ‖s₁ - s₂‖ := by
      simp [Prod.norm_def]
    rwa [hnorm] at h1
  calc ‖∫ z in closedBall (0 : ℂ) R', (χ (s₁, z) - χ (s₂, z))‖
      ≤ (L * ‖s₁ - s₂‖) * volume.real (closedBall (0 : ℂ) R') :=
        norm_setIntegral_le_of_norm_le_const hcb_fin hpt
    _ = L * volume.real (closedBall (0 : ℂ) R') * ‖s₁ - s₂‖ := by ring

end SubmersionFiber

/-! ## Part 2: 2D Integrability of `‖z‖ ^ (-(1 + γ))` and Inversion Jacobian -/

section PolarAndJacobian

/-- For `0 ≤ γ < 1`, the radial singularity `z ↦ ‖z‖ ^ (-(1 + γ))` is integrable on `openDisk 1`. -/
private lemma integrableOn_norm_rpow_openDisk {γ : ℝ} (hγ1 : γ < 1) :
    IntegrableOn (fun z : ℂ => ‖z‖ ^ (-(1 + γ))) (openDisk 1) volume := by
  have hmeas : AEStronglyMeasurable (fun z : ℂ => ‖z‖ ^ (-(1 + γ))) (volume.restrict (openDisk 1)) :=
    (continuous_norm.measurable.pow_const _).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  have hnonneg : ∀ z : ℂ, 0 ≤ ‖z‖ ^ (-(1 + γ)) := fun z => Real.rpow_nonneg (norm_nonneg z) _
  have hball_meas : MeasurableSet (openDisk 1) := isOpen_ball.measurableSet
  have hl1 :
      ∫⁻ z in openDisk 1, ‖‖z‖ ^ (-(1 + γ))‖ₑ =
        ∫⁻ z : ℂ, (openDisk 1).indicator (fun w : ℂ => ENNReal.ofReal (‖w‖ ^ (-(1 + γ)))) z := by
    rw [← lintegral_indicator hball_meas]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ openDisk 1
    · rw [indicator_of_mem hz, indicator_of_mem hz, Real.eNorm_eq_ofReal (hnonneg z)]
    · simp [hz]
  rw [hl1, ← Complex.lintegral_comp_polarCoord_symm]
  have hrad_int : IntegrableOn (fun r : ℝ => r ^ (-γ)) (Ioo (0 : ℝ) 1) volume := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) (r := -γ) (by linarith)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h
    exact h
  -- Compute via polar coordinates on Ioo 0 1 ×ˢ Ioo (-π) π
  have hpol_eq :
      (∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 •
          (openDisk 1).indicator (fun w : ℂ => ENNReal.ofReal (‖w‖ ^ (-(1 + γ))))
            (Complex.polarCoord.symm p)) =
      ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi, ENNReal.ofReal (p.1 ^ (-γ)) := by
    have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
      intro p hp
      exact ⟨hp.1.1, hp.2⟩
    have hdiff_zero :
        ∀ p ∈ polarCoord.target \ (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi),
          ENNReal.ofReal p.1 •
            (openDisk 1).indicator (fun w : ℂ => ENNReal.ofReal (‖w‖ ^ (-(1 + γ))))
              (Complex.polarCoord.symm p) = 0 := by
      intro p hp
      have hp1 : 0 < p.1 := hp.1.1
      have hge1 : 1 ≤ p.1 := by
        by_contra hlt
        push Not at hlt
        exact hp.2 ⟨⟨hp1, hlt⟩, hp.1.2⟩
      have hnotmem : Complex.polarCoord.symm p ∉ openDisk 1 := by
        rw [mem_openDisk, Complex.norm_polarCoord_symm, abs_of_pos hp1]
        linarith
      rw [indicator_of_notMem hnotmem, smul_zero]
    rw [← lintegral_indicator polarCoord.open_target.measurableSet,
      ← lintegral_indicator (isOpen_Ioo.prod isOpen_Ioo).measurableSet]
    refine lintegral_congr fun p => ?_
    by_cases hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi
    · have hp_t : p ∈ polarCoord.target := hsub hp
      have hp1 : 0 < p.1 := hp.1.1
      have hmem : Complex.polarCoord.symm p ∈ openDisk 1 := by
        rw [mem_openDisk, Complex.norm_polarCoord_symm, abs_of_pos hp1]
        exact hp.1.2
      simp only [indicator_of_mem hp, indicator_of_mem hp_t, indicator_of_mem hmem, smul_eq_mul,
        Complex.norm_polarCoord_symm, abs_of_pos hp1]
      rw [← ENNReal.ofReal_mul hp1.le]
      congr 1
      calc p.1 * p.1 ^ (-(1 + γ))
          = p.1 ^ (1 : ℝ) * p.1 ^ (-(1 + γ)) := by rw [Real.rpow_one]
        _ = p.1 ^ ((1 : ℝ) + -(1 + γ)) := (Real.rpow_add hp1 _ _).symm
        _ = p.1 ^ (-γ) := by ring_nf
    · by_cases hp_t : p ∈ polarCoord.target
      · rw [indicator_of_notMem hp, indicator_of_mem hp_t]
        exact hdiff_zero p ⟨hp_t, hp⟩
      · rw [indicator_of_notMem hp, indicator_of_notMem hp_t]
  rw [hpol_eq]
  have hprod :
      (∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi, ENNReal.ofReal (p.1 ^ (-γ))) =
        (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (-γ))) *
          volume (Ioo (-Real.pi) Real.pi) := by
    have hvol : (volume : Measure (ℝ × ℝ)).restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) =
        (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    rw [hvol, lintegral_prod _ (by fun_prop)]
    simp only [lintegral_const, Measure.restrict_apply_univ]
    rw [lintegral_mul_const _ (by fun_prop)]
  rw [hprod]
  have hrad_lt : (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (-γ))) < ⊤ := by
    have hlt := hrad_int.hasFiniteIntegral
    rw [HasFiniteIntegral] at hlt
    have heq :
        (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (-γ))) =
          ∫⁻ r in Ioo (0 : ℝ) 1, ‖r ^ (-γ)‖ₑ := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      exact (Real.eNorm_eq_ofReal (Real.rpow_nonneg hr.1.le _)).symm
    rw [heq]
    exact hlt
  have hθ_lt : volume (Ioo (-Real.pi) Real.pi) < ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  exact ENNReal.mul_lt_top hrad_lt hθ_lt

/-- Real determinant of left multiplication by `w : ℂ` on `ℂ` (viewed as a 2D real space) is `‖w‖²`. -/
private lemma det_mulLeft_real (w : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ w).restrictScalars ℝ).det = ‖w‖ ^ 2 := by
  let L : ℂ →ₗ[ℝ] ℂ := ((ContinuousLinearMap.toSpanSingleton ℂ w).restrictScalars ℝ).toLinearMap
  change LinearMap.det L = ‖w‖ ^ 2
  rw [← LinearMap.det_toMatrix Complex.basisOneI L]
  rw [Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L 0 0 = w.re := by
    simp [LinearMap.toMatrix_apply, L]
  have h10 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L 1 0 = w.im := by
    simp [LinearMap.toMatrix_apply, L]
  have h01 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L 0 1 = -w.im := by
    simp [LinearMap.toMatrix_apply, L]
  have h11 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L 1 1 = w.re := by
    simp [LinearMap.toMatrix_apply, L]
  rw [h00, h10, h01, h11]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- Change of variables `z₁ ↦ s / z₁` on `annulus ‖s‖ 1` for the `zz` component. -/
private lemma snc_zz_change_of_variables {s : ℂ} (hs : s ≠ 0) (g : ℂ × ℂ → ℝ) :
    (∫ z₁ in annulus ‖s‖ 1, (‖s‖ ^ 2 / ‖z₁‖ ^ 4) * g (z₁, s / z₁)) =
      ∫ z₂ in annulus ‖s‖ 1, g (s / z₂, z₂) := by
  let φ : ℂ → ℂ := fun z => s / z
  let A : Set ℂ := annulus ‖s‖ 1
  have hA_meas : MeasurableSet A :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have hA_nz : ∀ z ∈ A, z ≠ 0 := by
    intro z hz h0
    have h1 : ‖s‖ < ‖z‖ := hz.1
    rw [h0, norm_zero] at h1
    exact not_lt.mpr (norm_nonneg s) h1
  have hφ_inj : Set.InjOn φ A := by
    intro z₁ hz₁ z₂ hz₂ h
    have hz₁_ne : z₁ ≠ 0 := hA_nz z₁ hz₁
    have hz₂_ne : z₂ ≠ 0 := hA_nz z₂ hz₂
    have h1 : s / z₁ = s / z₂ := h
    field_simp [hz₁_ne, hz₂_ne, hs] at h1
    exact h1.symm
  have hφ_img : φ '' A = A := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
      have hz_pos : 0 < ‖z‖ := lt_trans hs_pos hz.1
      rw [mem_annulus, norm_div]
      exact ⟨(lt_div_iff₀ hz_pos).mpr (by nlinarith [hz.2]),
        (div_lt_one hz_pos).mpr hz.1⟩
    · intro hw
      have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
      have hw_pos : 0 < ‖w‖ := lt_trans hs_pos hw.1
      have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
      refine ⟨s / w, ?_, ?_⟩
      · rw [mem_annulus, norm_div]
        exact ⟨(lt_div_iff₀ hw_pos).mpr (by nlinarith [hw.2]),
          (div_lt_one hw_pos).mpr hw.1⟩
      · simp only [φ]; field_simp [hw_ne]
  have hφ_fderiv : ∀ z ∈ A,
      HasFDerivWithinAt φ ((ContinuousLinearMap.toSpanSingleton ℂ (-s / z ^ 2)).restrictScalars ℝ) A z := by
    intro z hz
    have hz_ne : z ≠ 0 := hA_nz z hz
    have hd : HasDerivAt φ (-s / z ^ 2) z := by
      have h1 := (hasDerivAt_const z s).fun_div (hasDerivAt_id z) hz_ne
      simpa [φ] using h1
    exact (hd.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hcov :=
    MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hA_meas hφ_fderiv hφ_inj
      (fun z₂ : ℂ => g (s / z₂, z₂))
  rw [hφ_img] at hcov
  rw [hcov]
  refine setIntegral_congr_fun hA_meas fun z₁ hz₁ => ?_
  have hz₁_ne : z₁ ≠ 0 := hA_nz z₁ hz₁
  rw [det_mulLeft_real (-s / z₁ ^ 2)]
  have hdet_eq : |‖-s / z₁ ^ 2‖ ^ 2| = ‖s‖ ^ 2 / ‖z₁‖ ^ 4 := by
    rw [abs_of_nonneg (sq_nonneg _), norm_div, norm_neg, norm_pow, div_pow]
    ring
  rw [hdet_eq, smul_eq_mul]
  congr 2
  simp only [φ]
  field_simp [hz₁_ne]

end PolarAndJacobian

/-! ## Part 3: Pointwise Interpolation and Hölder Bounds for the Four Nodal Terms -/

section NodalTerms

/-- Interpolation inequality: if `0 ≤ x`, `x ≤ K / r`, and `x ≤ K * d / r ^ 2` with `r > 0`,
`K ≥ 0`, `d ≥ 0`, `0 < γ < 1`, then `x ≤ K * d ^ γ * r ^ (-(1 + γ))`. -/
private lemma rpow_interpolate {x K d r γ : ℝ}
    (hx0 : 0 ≤ x) (hK0 : 0 ≤ K) (hd0 : 0 ≤ d) (hr : 0 < r) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (h1 : x ≤ K / r) (h2 : x ≤ K * d / r ^ 2) :
    x ≤ K * d ^ γ * r ^ (-(1 + γ)) := by
  by_cases hx : x = 0
  · rw [hx]; positivity
  have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
  have h1_pos : 0 < K / r := lt_of_lt_of_le hx_pos h1
  have h2_pos : 0 < K * d / r ^ 2 := lt_of_lt_of_le hx_pos h2
  have hK_pos : 0 < K := by
    by_contra hle; push Not at hle
    have hK0' : K = 0 := le_antisymm hle hK0
    rw [hK0', zero_div] at h1_pos; linarith
  have hd_pos : 0 < d := by
    by_contra hle; push Not at hle
    have hd0' : d = 0 := le_antisymm hle hd0
    rw [hd0', mul_zero, zero_div] at h2_pos; linarith
  have h1g : 0 < 1 - γ := sub_pos.mpr hγ1
  have hpow : x = x ^ (1 - γ) * x ^ γ := by
    rw [← Real.rpow_add hx_pos]
    simp
  rw [hpow]
  calc x ^ (1 - γ) * x ^ γ
      ≤ (K / r) ^ (1 - γ) * (K * d / r ^ 2) ^ γ := by
        gcongr
    _ = (K ^ (1 - γ) / r ^ (1 - γ)) * ((K ^ γ * d ^ γ) / (r ^ (2 : ℝ)) ^ γ) := by
        rw [Real.div_rpow hK_pos.le hr.le, Real.div_rpow (mul_nonneg hK_pos.le hd_pos.le) (sq_nonneg r),
          Real.mul_rpow hK_pos.le hd_pos.le, Real.rpow_two]
    _ = (K ^ (1 - γ) * K ^ γ) * d ^ γ / (r ^ (1 - γ) * r ^ (2 * γ)) := by
        rw [← Real.rpow_mul hr.le]
        ring
    _ = K * d ^ γ * r ^ (-(1 + γ)) := by
        rw [← Real.rpow_add hK_pos, ← Real.rpow_add hr, sub_add_cancel, Real.rpow_one,
          div_eq_mul_inv, ← Real.rpow_neg hr.le]
        congr 2
        ring

/-- Extending an integral from `annulus ‖s‖ 1` to `openDisk 1` when the integrand vanishes for
`0 < ‖z‖ ≤ ‖s‖`. -/
private lemma setIntegral_annulus_eq_openDisk {s : ℂ}
    {F : ℂ → ℝ} (hvanish : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ ‖s‖ → F z = 0) :
    (∫ z in annulus ‖s‖ 1, F z) = ∫ z in openDisk 1, F z := by
  have hsub : annulus ‖s‖ 1 ⊆ openDisk 1 := fun z hz => by
    rw [mem_openDisk]; exact hz.2
  have hdiff : openDisk 1 \ annulus ‖s‖ 1 ⊆ {0} ∪ {z : ℂ | z ≠ 0 ∧ ‖z‖ ≤ ‖s‖} := by
    intro z hz
    by_cases hz0 : z = 0
    · exact Or.inl hz0
    · right
      refine ⟨hz0, ?_⟩
      by_contra hgt
      push Not at hgt
      exact hz.2 ⟨hgt, mem_openDisk.mp hz.1⟩
  have hae : ∀ᵐ z ∂volume, z ∈ openDisk 1 \ annulus ‖s‖ 1 → F z = 0 := by
    have hzero_ae : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hzero_ae] with z hz0 hmem
    rcases hdiff hmem with h0 | ⟨_, hle⟩
    · exact absurd h0 hz0
    · exact hvanish z hz0 hle
  exact (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    isOpen_ball.measurableSet.nullMeasurableSet hsub hae).symm

/-- Lipschitz (hence `γ`-Hölder) bound for an `ss`-type nodal integral `s ↦ ∫_{openDisk 1} f(z, s/z)`. -/
private lemma nodal_ss_lipschitz {r_supp : ℝ} {f : ℂ × ℂ → ℝ}
    (hf_smooth : ContDiff ℝ ∞ f)
    (hf_supp : ∀ p : ℂ × ℂ, p ∉ openDisk r_supp ×ˢ openDisk r_supp → f p = 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ s₁ ∈ openDisk 1, ∀ s₂ ∈ openDisk 1,
        |(∫ z in openDisk 1, f (z, s₁ / z)) - (∫ z in openDisk 1, f (z, s₂ / z))| ≤
          C * ‖s₁ - s₂‖ := by
  have hcsupp : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : ℂ) r_supp).prod (isCompact_closedBall (0 : ℂ) r_supp)) ?_
    intro p hp
    by_contra hnot
    apply hp
    apply hf_supp
    intro hmem
    exact hnot ⟨ball_subset_closedBall hmem.1, ball_subset_closedBall hmem.2⟩
  obtain ⟨L, hL0, hLip⟩ := exists_lipschitz_of_contDiff_hasCompactSupport hf_smooth hcsupp
  obtain ⟨M₀, hM₀⟩ := hcsupp.exists_bound_of_continuous hf_smooth.continuous
  let M : ℝ := max M₀ 0
  have hinv_int : IntegrableOn (fun z : ℂ => ‖z‖⁻¹) (openDisk 1) volume := by
    have h := integrableOn_norm_rpow_openDisk (γ := 0) zero_lt_one
    refine h.congr_fun (fun z _ => ?_) isOpen_ball.measurableSet
    simp [Real.rpow_neg_one]
  let Iinv : ℝ := ∫ z in openDisk 1, ‖z‖⁻¹
  have hIinv_nonneg : 0 ≤ Iinv := integral_nonneg fun z => inv_nonneg.mpr (norm_nonneg z)
  have hint_s : ∀ s : ℂ, IntegrableOn (fun z : ℂ => f (z, s / z)) (openDisk 1) volume := fun s => by
    have hcont : ContinuousOn (fun z : ℂ => f (z, s / z)) (openDisk 1 \ {0}) :=
      hf_smooth.continuous.comp_continuousOn
        (continuousOn_id.prodMk (continuousOn_const.div continuousOn_id fun z (hz : z ∈ openDisk 1 \ {0}) => hz.2))
    have hmeas : AEStronglyMeasurable (fun z : ℂ => f (z, s / z)) (volume.restrict (openDisk 1)) := by
      have hae : (openDisk 1 \ {(0 : ℂ)} : Set ℂ) =ᵐ[volume] openDisk 1 :=
        sdiff_ae_eq_self.mpr (by simp [measure_singleton])
      rw [← Measure.restrict_congr_set hae]
      exact hcont.aestronglyMeasurable (isOpen_ball.sdiff isClosed_singleton).measurableSet
    have hball_fin : volume (openDisk 1) < ⊤ :=
      lt_of_le_of_lt (measure_mono ball_subset_closedBall)
        (isCompact_closedBall (0 : ℂ) 1).measure_lt_top
    refine Integrable.mono' (integrableOn_const (hs := hball_fin.ne) (C := M)) hmeas ?_
    filter_upwards with z
    exact le_trans (hM₀ (z, s / z)) (le_max_left _ _)
  refine ⟨L * Iinv, mul_nonneg hL0 hIinv_nonneg, fun s₁ _ s₂ _ => ?_⟩
  rw [← integral_sub (hint_s s₁) (hint_s s₂), ← Real.norm_eq_abs]
  have hzero_ae : ∀ᵐ z : ℂ ∂(volume.restrict (openDisk 1)), z ≠ 0 := by
    rw [ae_restrict_iff' (s := openDisk 1) isOpen_ball.measurableSet]
    have h0 : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [h0] with z hz _
    exact hz
  have hbound : ∀ᵐ z ∂(volume.restrict (openDisk 1)),
      ‖f (z, s₁ / z) - f (z, s₂ / z)‖ ≤ (L * ‖s₁ - s₂‖) * ‖z‖⁻¹ := by
    filter_upwards [hzero_ae] with z hz
    have h1 := hLip (z, s₁ / z) (z, s₂ / z)
    have hnorm : ‖(z, s₁ / z) - (z, s₂ / z)‖ = ‖s₁ - s₂‖ * ‖z‖⁻¹ := by
      simp only [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      rw [← sub_div, norm_div, div_eq_mul_inv]
    rw [hnorm] at h1
    linarith
  calc ‖∫ z in openDisk 1, (f (z, s₁ / z) - f (z, s₂ / z))‖
      ≤ ∫ z in openDisk 1, ‖f (z, s₁ / z) - f (z, s₂ / z)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z in openDisk 1, (L * ‖s₁ - s₂‖) * ‖z‖⁻¹ :=
        integral_mono_ae ((hint_s s₁).sub (hint_s s₂)).norm (hinv_int.const_mul _) hbound
    _ = (L * ‖s₁ - s₂‖) * Iinv := integral_const_mul _ _
    _ = L * Iinv * ‖s₁ - s₂‖ := by ring

/-- Pointwise `O(‖z‖⁻¹)` and `O(‖s₁ - s₂‖ / ‖z‖²)` bounds for the cross-term `g(z, s/z) * (s/z²)`
(or with conjugation on `s/z²`). -/
private lemma nodal_cross_holder {r_supp γ : ℝ} {g : ℂ × ℂ → ℂ}
    (hr1 : r_supp < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hg_smooth : ContDiff ℝ ∞ g)
    (hg_supp : ∀ p : ℂ × ℂ, p ∉ openDisk r_supp ×ˢ openDisk r_supp → g p = 0)
    (w : ℂ → ℂ → ℂ)
    (hw_norm : ∀ s z : ℂ, z ≠ 0 → ‖w s z‖ = ‖s‖ / ‖z‖ ^ 2)
    (hw_sub : ∀ s₁ s₂ z : ℂ, z ≠ 0 → ‖w s₁ z - w s₂ z‖ = ‖s₁ - s₂‖ / ‖z‖ ^ 2)
    (hw_cont : ∀ s : ℂ, ContinuousOn (w s) (openDisk 1 \ {0})) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ s₁ ∈ openDisk 1, ∀ s₂ ∈ openDisk 1,
        |(∫ z in openDisk 1, (g (z, s₁ / z) * w s₁ z).re) -
          (∫ z in openDisk 1, (g (z, s₂ / z) * w s₂ z).re)| ≤
          C * ‖s₁ - s₂‖ ^ γ := by
  have hcsupp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : ℂ) r_supp).prod (isCompact_closedBall (0 : ℂ) r_supp)) ?_
    intro p hp
    by_contra hnot
    apply hp
    apply hg_supp
    intro hmem
    exact hnot ⟨ball_subset_closedBall hmem.1, ball_subset_closedBall hmem.2⟩
  obtain ⟨L, hL0, hLip⟩ := exists_lipschitz_of_contDiff_hasCompactSupport hg_smooth hcsupp
  obtain ⟨M₀, hM₀⟩ := hcsupp.exists_bound_of_continuous hg_smooth.continuous
  let M : ℝ := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM_bd : ∀ p : ℂ × ℂ, ‖g p‖ ≤ M := fun p => le_trans (hM₀ p) (le_max_left _ _)
  let K : ℝ := 2 * M + L
  have hK0 : 0 ≤ K := by positivity
  have hvan : ∀ s z : ℂ, z ≠ 0 → ‖z‖ ≤ ‖s‖ → g (z, s / z) = 0 := by
    intro s z hz hle
    apply hg_supp
    intro hmem
    have hlt : ‖s / z‖ < r_supp := mem_openDisk.mp hmem.2
    rw [norm_div] at hlt
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hge1 : 1 ≤ ‖s‖ / ‖z‖ := (one_le_div hz_pos).mpr hle
    linarith
  have hF_size : ∀ s z : ℂ, z ≠ 0 → ‖g (z, s / z) * w s z‖ ≤ M / ‖z‖ := by
    intro s z hz
    by_cases hle : ‖z‖ ≤ ‖s‖
    · rw [hvan s z hz hle, zero_mul, norm_zero]
      exact div_nonneg hM0 (norm_nonneg z)
    · push Not at hle
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      rw [norm_mul, hw_norm s z hz]
      calc ‖g (z, s / z)‖ * (‖s‖ / ‖z‖ ^ 2)
          ≤ M * (‖z‖ / ‖z‖ ^ 2) := by gcongr; exact hM_bd _
        _ = M / ‖z‖ := by field_simp [ne_of_gt hz_pos]
  have hF_diff1 : ∀ s₁ s₂ z : ℂ, z ≠ 0 →
      ‖g (z, s₁ / z) * w s₁ z - g (z, s₂ / z) * w s₂ z‖ ≤ K / ‖z‖ := by
    intro s₁ s₂ z hz
    calc ‖g (z, s₁ / z) * w s₁ z - g (z, s₂ / z) * w s₂ z‖
        ≤ ‖g (z, s₁ / z) * w s₁ z‖ + ‖g (z, s₂ / z) * w s₂ z‖ := norm_sub_le _ _
      _ ≤ M / ‖z‖ + M / ‖z‖ := add_le_add (hF_size s₁ z hz) (hF_size s₂ z hz)
      _ = (2 * M) / ‖z‖ := by ring
      _ ≤ K / ‖z‖ := by
          gcongr
          simp only [K]; linarith
  have hF_diff2 : ∀ s₁ s₂ z : ℂ, z ≠ 0 →
      ‖g (z, s₁ / z) * w s₁ z - g (z, s₂ / z) * w s₂ z‖ ≤ K * ‖s₁ - s₂‖ / ‖z‖ ^ 2 := by
    intro s₁ s₂ z hz
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hLip_z : ‖g (z, s₁ / z) - g (z, s₂ / z)‖ ≤ L * ‖s₁ - s₂‖ / ‖z‖ := by
      have h1 := hLip (z, s₁ / z) (z, s₂ / z)
      have hnorm : ‖(z, s₁ / z) - (z, s₂ / z)‖ = ‖s₁ - s₂‖ / ‖z‖ := by
        simp only [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero]
        rw [max_eq_right (norm_nonneg _), ← sub_div, norm_div]
      rw [hnorm, ← mul_div_assoc] at h1
      exact h1
    by_cases h1 : ‖z‖ ≤ ‖s₁‖ <;> by_cases h2 : ‖z‖ ≤ ‖s₂‖
    · rw [hvan s₁ z hz h1, hvan s₂ z hz h2]
      simp only [zero_mul, sub_self, norm_zero]
      positivity
    · push Not at h2
      have hv1 : g (z, s₁ / z) = 0 := hvan s₁ z hz h1
      rw [hv1, zero_mul, zero_sub, norm_neg, norm_mul, hw_norm s₂ z hz]
      have hgs2 : ‖g (z, s₂ / z)‖ ≤ L * ‖s₁ - s₂‖ / ‖z‖ := by
        have := hLip_z
        rw [hv1, zero_sub, norm_neg] at this
        exact this
      calc ‖g (z, s₂ / z)‖ * (‖s₂‖ / ‖z‖ ^ 2)
          ≤ (L * ‖s₁ - s₂‖ / ‖z‖) * (‖z‖ / ‖z‖ ^ 2) := by gcongr
        _ = L * ‖s₁ - s₂‖ / ‖z‖ ^ 2 := by field_simp [ne_of_gt hz_pos]
        _ ≤ K * ‖s₁ - s₂‖ / ‖z‖ ^ 2 := by gcongr; simp only [K]; linarith
    · push Not at h1
      have hv2 : g (z, s₂ / z) = 0 := hvan s₂ z hz h2
      rw [hv2, zero_mul, sub_zero, norm_mul, hw_norm s₁ z hz]
      have hgs1 : ‖g (z, s₁ / z)‖ ≤ L * ‖s₁ - s₂‖ / ‖z‖ := by
        have := hLip_z
        rw [hv2, sub_zero] at this
        exact this
      calc ‖g (z, s₁ / z)‖ * (‖s₁‖ / ‖z‖ ^ 2)
          ≤ (L * ‖s₁ - s₂‖ / ‖z‖) * (‖z‖ / ‖z‖ ^ 2) := by gcongr
        _ = L * ‖s₁ - s₂‖ / ‖z‖ ^ 2 := by field_simp [ne_of_gt hz_pos]
        _ ≤ K * ‖s₁ - s₂‖ / ‖z‖ ^ 2 := by gcongr; simp only [K]; linarith
    · push Not at h1 h2
      have hsplit : g (z, s₁ / z) * w s₁ z - g (z, s₂ / z) * w s₂ z =
          g (z, s₁ / z) * (w s₁ z - w s₂ z) + (g (z, s₁ / z) - g (z, s₂ / z)) * w s₂ z := by ring
      rw [hsplit]
      calc ‖g (z, s₁ / z) * (w s₁ z - w s₂ z) + (g (z, s₁ / z) - g (z, s₂ / z)) * w s₂ z‖
          ≤ ‖g (z, s₁ / z) * (w s₁ z - w s₂ z)‖ + ‖(g (z, s₁ / z) - g (z, s₂ / z)) * w s₂ z‖ :=
            norm_add_le _ _
        _ = ‖g (z, s₁ / z)‖ * (‖s₁ - s₂‖ / ‖z‖ ^ 2) +
              ‖g (z, s₁ / z) - g (z, s₂ / z)‖ * (‖s₂‖ / ‖z‖ ^ 2) := by
            rw [norm_mul, norm_mul, hw_sub s₁ s₂ z hz, hw_norm s₂ z hz]
        _ ≤ M * (‖s₁ - s₂‖ / ‖z‖ ^ 2) + (L * ‖s₁ - s₂‖ / ‖z‖) * (‖z‖ / ‖z‖ ^ 2) := by
            gcongr
            exact hM_bd _
        _ = (M + L) * ‖s₁ - s₂‖ / ‖z‖ ^ 2 := by field_simp [ne_of_gt hz_pos]
        _ ≤ K * ‖s₁ - s₂‖ / ‖z‖ ^ 2 := by gcongr; simp only [K]; linarith
  have hinv_int : IntegrableOn (fun z : ℂ => ‖z‖⁻¹) (openDisk 1) volume := by
    have h := integrableOn_norm_rpow_openDisk (γ := 0) zero_lt_one
    refine h.congr_fun (fun z _ => ?_) isOpen_ball.measurableSet
    simp [Real.rpow_neg_one]
  have hrpow_int : IntegrableOn (fun z : ℂ => ‖z‖ ^ (-(1 + γ))) (openDisk 1) volume :=
    integrableOn_norm_rpow_openDisk hγ1
  have hzero_ae : ∀ᵐ z : ℂ ∂(volume.restrict (openDisk 1)), z ≠ 0 := by
    rw [ae_restrict_iff' (s := openDisk 1) isOpen_ball.measurableSet]
    have h0 : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [h0] with z hz _
    exact hz
  have hint_s : ∀ s : ℂ,
      IntegrableOn (fun z : ℂ => (g (z, s / z) * w s z).re) (openDisk 1) volume := fun s => by
    have hcont : ContinuousOn (fun z : ℂ => (g (z, s / z) * w s z).re) (openDisk 1 \ {0}) :=
      Complex.continuous_re.comp_continuousOn <|
        (hg_smooth.continuous.comp_continuousOn
          (continuousOn_id.prodMk (continuousOn_const.div continuousOn_id fun z (hz : z ∈ openDisk 1 \ {0}) => hz.2))).mul
          (hw_cont s)
    have hmeas : AEStronglyMeasurable (fun z : ℂ => (g (z, s / z) * w s z).re)
        (volume.restrict (openDisk 1)) := by
      have hae : (openDisk 1 \ {(0 : ℂ)} : Set ℂ) =ᵐ[volume] openDisk 1 :=
        sdiff_ae_eq_self.mpr (by simp [measure_singleton])
      rw [← Measure.restrict_congr_set hae]
      exact hcont.aestronglyMeasurable (isOpen_ball.sdiff isClosed_singleton).measurableSet
    refine Integrable.mono' (hinv_int.const_mul M) hmeas ?_
    filter_upwards [hzero_ae] with z hz
    rw [Real.norm_eq_abs]
    calc |(g (z, s / z) * w s z).re|
        ≤ ‖g (z, s / z) * w s z‖ := Complex.abs_re_le_norm _
      _ ≤ M / ‖z‖ := hF_size s z hz
      _ = M * ‖z‖⁻¹ := div_eq_mul_inv M ‖z‖
  let Iγ : ℝ := ∫ z in openDisk 1, ‖z‖ ^ (-(1 + γ))
  have hIγ_nonneg : 0 ≤ Iγ := integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg z) _
  refine ⟨K * Iγ, mul_nonneg hK0 hIγ_nonneg, fun s₁ _ s₂ _ => ?_⟩
  rw [← integral_sub (hint_s s₁) (hint_s s₂), ← Real.norm_eq_abs]
  have hpt : ∀ᵐ z ∂(volume.restrict (openDisk 1)),
      ‖(g (z, s₁ / z) * w s₁ z).re - (g (z, s₂ / z) * w s₂ z).re‖ ≤
        (K * ‖s₁ - s₂‖ ^ γ) * ‖z‖ ^ (-(1 + γ)) := by
    filter_upwards [hzero_ae] with z hz
    have hre : ‖(g (z, s₁ / z) * w s₁ z).re - (g (z, s₂ / z) * w s₂ z).re‖ ≤
        ‖g (z, s₁ / z) * w s₁ z - g (z, s₂ / z) * w s₂ z‖ := by
      rw [Real.norm_eq_abs, ← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    exact le_trans hre (rpow_interpolate (norm_nonneg _) hK0 (norm_nonneg _)
      (norm_pos_iff.mpr hz) hγ0 hγ1 (hF_diff1 s₁ s₂ z hz) (hF_diff2 s₁ s₂ z hz))
  calc ‖∫ z in openDisk 1, ((g (z, s₁ / z) * w s₁ z).re - (g (z, s₂ / z) * w s₂ z).re)‖
      ≤ ∫ z in openDisk 1, ‖(g (z, s₁ / z) * w s₁ z).re - (g (z, s₂ / z) * w s₂ z).re‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ z in openDisk 1, (K * ‖s₁ - s₂‖ ^ γ) * ‖z‖ ^ (-(1 + γ)) :=
        integral_mono_ae ((hint_s s₁).sub (hint_s s₂)).norm (hrpow_int.const_mul _) hpt
    _ = (K * ‖s₁ - s₂‖ ^ γ) * Iγ := integral_const_mul _ _
    _ = K * Iγ * ‖s₁ - s₂‖ ^ γ := by ring

/-- Decomposition of `sncNodalFiberIntegral η s` into four `openDisk 1` integrals for all
`s ∈ openDisk 1`. -/
private lemma sncNodalFiberIntegral_decomp {r_supp : ℝ} {η : CoreForm11}
    (hr1 : r_supp < 1)
    (hss : ContDiff ℝ ∞ η.ss) (hsz : ContDiff ℝ ∞ η.sz)
    (hzs : ContDiff ℝ ∞ η.zs) (hzz : ContDiff ℝ ∞ η.zz)
    (hsupp : ∀ p : ℂ × ℂ, p ∉ openDisk r_supp ×ˢ openDisk r_supp →
      η.ss p = 0 ∧ η.sz p = 0 ∧ η.zs p = 0 ∧ η.zz p = 0)
    {s : ℂ} (hs : s ∈ openDisk 1) :
    sncNodalFiberIntegral η s =
      (∫ z in openDisk 1, (η.ss (z, s / z)).re) -
      (∫ z in openDisk 1, (η.sz (z, s / z) * (starRingEnd ℂ s / (starRingEnd ℂ z) ^ 2)).re) -
      (∫ z in openDisk 1, (η.zs (z, s / z) * (s / z ^ 2)).re) +
      (∫ z in openDisk 1, (η.zz (s / z, z)).re) := by
  by_cases hs0 : s = 0
  · subst hs0
    simp [sncNodalFiberIntegral]
  · simp only [sncNodalFiberIntegral, hs0, ite_false]
    have hA_open : IsOpen (annulus ‖s‖ 1) :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hA_fin : volume (annulus ‖s‖ 1) < ⊤ :=
      lt_of_le_of_lt (measure_mono (fun z hz => ball_subset_closedBall (mem_openDisk.mpr hz.2)))
        (isCompact_closedBall (0 : ℂ) 1).measure_lt_top
    have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
    have hnz_A : ∀ z ∈ annulus ‖s‖ 1, z ≠ 0 := fun z hz => norm_pos_iff.mp (lt_trans hs_pos hz.1)
    have hcsupp_all : ∀ (f : ℂ × ℂ → ℂ), ContDiff ℝ ∞ f →
        (∀ p ∉ openDisk r_supp ×ˢ openDisk r_supp, f p = 0) → ∃ M : ℝ, ∀ p, ‖f p‖ ≤ M := by
      intro f hf hfs
      have hcs : HasCompactSupport f :=
        HasCompactSupport.of_support_subset_isCompact
          ((isCompact_closedBall 0 r_supp).prod (isCompact_closedBall 0 r_supp))
          (fun p hp => by
            by_contra hnot; apply hp; apply hfs
            intro hm; exact hnot ⟨ball_subset_closedBall hm.1, ball_subset_closedBall hm.2⟩)
      exact hcs.exists_bound_of_continuous hf.continuous
    obtain ⟨Mss, hMss⟩ := hcsupp_all η.ss hss (fun p hp => (hsupp p hp).1)
    obtain ⟨Msz, hMsz⟩ := hcsupp_all η.sz hsz (fun p hp => (hsupp p hp).2.1)
    obtain ⟨Mzs, hMzs⟩ := hcsupp_all η.zs hzs (fun p hp => (hsupp p hp).2.2.1)
    obtain ⟨Mzz, hMzz⟩ := hcsupp_all η.zz hzz (fun p hp => (hsupp p hp).2.2.2)
    have hdiv_cont : ContinuousOn (fun z : ℂ => (z, s / z)) (annulus ‖s‖ 1) :=
      continuousOn_id.prodMk (continuousOn_const.div continuousOn_id hnz_A)
    have hint_ss : IntegrableOn (fun z : ℂ => (η.ss (z, s / z)).re) (annulus ‖s‖ 1) := by
      refine Integrable.mono' (integrableOn_const (hs := hA_fin.ne) (C := max Mss 0))
        ((Complex.continuous_re.comp_continuousOn (hss.continuous.comp_continuousOn hdiv_cont)).aestronglyMeasurable
          hA_open.measurableSet) ?_
      filter_upwards with z
      rw [Real.norm_eq_abs]
      exact le_trans (Complex.abs_re_le_norm _) (le_trans (hMss _) (le_max_left _ _))
    have hint_sz : IntegrableOn
        (fun z : ℂ => (η.sz (z, s / z) * (starRingEnd ℂ s / (starRingEnd ℂ z) ^ 2)).re) (annulus ‖s‖ 1) := by
      have hcont : ContinuousOn
          (fun z : ℂ => (η.sz (z, s / z) * (starRingEnd ℂ s / (starRingEnd ℂ z) ^ 2)).re) (annulus ‖s‖ 1) :=
        Complex.continuous_re.comp_continuousOn <|
          (hsz.continuous.comp_continuousOn hdiv_cont).mul
            (continuousOn_const.div ((Complex.continuous_conj.continuousOn).pow 2) fun z hz =>
              pow_ne_zero 2 (star_ne_zero.mpr (hnz_A z hz)))
      refine Integrable.mono' (integrableOn_const (hs := hA_fin.ne) (C := max Msz 0 / ‖s‖))
        (hcont.aestronglyMeasurable hA_open.measurableSet) ?_
      rw [ae_restrict_iff' hA_open.measurableSet]
      filter_upwards with z hz
      rw [Real.norm_eq_abs]
      have h1 : ‖starRingEnd ℂ s / (starRingEnd ℂ z) ^ 2‖ ≤ 1 / ‖s‖ := by
        rw [norm_div, norm_pow, Complex.norm_conj, Complex.norm_conj]
        have hsq : ‖s‖ ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [hz.1]
        calc ‖s‖ / ‖z‖ ^ 2 ≤ ‖s‖ / ‖s‖ ^ 2 := by gcongr
          _ = 1 / ‖s‖ := by field_simp [ne_of_gt hs_pos]
      calc |(η.sz (z, s / z) * (starRingEnd ℂ s / (starRingEnd ℂ z) ^ 2)).re|
          ≤ ‖η.sz (z, s / z)‖ * ‖starRingEnd ℂ s / (starRingEnd ℂ z) ^ 2‖ := by
            rw [← norm_mul]; exact Complex.abs_re_le_norm _
        _ ≤ max Msz 0 * (1 / ‖s‖) := by gcongr; exact le_trans (hMsz _) (le_max_left _ _)
        _ = max Msz 0 / ‖s‖ := by ring
    have hint_zs : IntegrableOn
        (fun z : ℂ => (η.zs (z, s / z) * (s / z ^ 2)).re) (annulus ‖s‖ 1) := by
      have hcont : ContinuousOn
          (fun z : ℂ => (η.zs (z, s / z) * (s / z ^ 2)).re) (annulus ‖s‖ 1) :=
        Complex.continuous_re.comp_continuousOn <|
          (hzs.continuous.comp_continuousOn hdiv_cont).mul
            (continuousOn_const.div (continuousOn_id.pow 2) fun z hz => pow_ne_zero 2 (hnz_A z hz))
      refine Integrable.mono' (integrableOn_const (hs := hA_fin.ne) (C := max Mzs 0 / ‖s‖))
        (hcont.aestronglyMeasurable hA_open.measurableSet) ?_
      rw [ae_restrict_iff' hA_open.measurableSet]
      filter_upwards with z hz
      rw [Real.norm_eq_abs]
      have h1 : ‖s / z ^ 2‖ ≤ 1 / ‖s‖ := by
        rw [norm_div, norm_pow]
        have hsq : ‖s‖ ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [hz.1]
        calc ‖s‖ / ‖z‖ ^ 2 ≤ ‖s‖ / ‖s‖ ^ 2 := by gcongr
          _ = 1 / ‖s‖ := by field_simp [ne_of_gt hs_pos]
      calc |(η.zs (z, s / z) * (s / z ^ 2)).re|
          ≤ ‖η.zs (z, s / z)‖ * ‖s / z ^ 2‖ := by
            rw [← norm_mul]; exact Complex.abs_re_le_norm _
        _ ≤ max Mzs 0 * (1 / ‖s‖) := by gcongr; exact le_trans (hMzs _) (le_max_left _ _)
        _ = max Mzs 0 / ‖s‖ := by ring
    have hint_zz : IntegrableOn
        (fun z : ℂ => (η.zz (z, s / z) * ((‖s‖ ^ 2 / ‖z‖ ^ 4 : ℝ) : ℂ)).re) (annulus ‖s‖ 1) := by
      have hcont : ContinuousOn
          (fun z : ℂ => (η.zz (z, s / z) * ((‖s‖ ^ 2 / ‖z‖ ^ 4 : ℝ) : ℂ)).re) (annulus ‖s‖ 1) :=
        Complex.continuous_re.comp_continuousOn <|
          (hzz.continuous.comp_continuousOn hdiv_cont).mul
            (Complex.continuous_ofReal.comp_continuousOn
              (continuousOn_const.div (continuous_norm.continuousOn.pow 4) fun z hz =>
                pow_ne_zero 4 (norm_ne_zero_iff.mpr (hnz_A z hz))))
      refine Integrable.mono' (integrableOn_const (hs := hA_fin.ne) (C := max Mzz 0 / ‖s‖ ^ 2))
        (hcont.aestronglyMeasurable hA_open.measurableSet) ?_
      rw [ae_restrict_iff' hA_open.measurableSet]
      filter_upwards with z hz
      rw [Real.norm_eq_abs]
      have hpow4 : ‖s‖ ^ 4 ≤ ‖z‖ ^ 4 := pow_le_pow_left₀ hs_pos.le hz.1.le 4
      have h1 : ‖((‖s‖ ^ 2 / ‖z‖ ^ 4 : ℝ) : ℂ)‖ ≤ 1 / ‖s‖ ^ 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        calc ‖s‖ ^ 2 / ‖z‖ ^ 4 ≤ ‖s‖ ^ 2 / ‖s‖ ^ 4 := by gcongr
          _ = 1 / ‖s‖ ^ 2 := by field_simp [ne_of_gt hs_pos]
      calc |(η.zz (z, s / z) * ((‖s‖ ^ 2 / ‖z‖ ^ 4 : ℝ) : ℂ)).re|
          ≤ ‖η.zz (z, s / z)‖ * ‖((‖s‖ ^ 2 / ‖z‖ ^ 4 : ℝ) : ℂ)‖ := by
            rw [← norm_mul]; exact Complex.abs_re_le_norm _
        _ ≤ max Mzz 0 * (1 / ‖s‖ ^ 2) := by gcongr; exact le_trans (hMzz _) (le_max_left _ _)
        _ = max Mzz 0 / ‖s‖ ^ 2 := by ring
    -- Split the sum of four real parts on annulus ‖s‖ 1.
    have hre_split :
        (fun z₁ : ℂ =>
          (η.ss (z₁, s / z₁) - η.sz (z₁, s / z₁) * (starRingEnd ℂ s / (starRingEnd ℂ z₁) ^ 2) -
            η.zs (z₁, s / z₁) * (s / z₁ ^ 2) +
            η.zz (z₁, s / z₁) * ((‖s‖ ^ 2 / ‖z₁‖ ^ 4 : ℝ) : ℂ)).re) =
        fun z₁ =>
          ((η.ss (z₁, s / z₁)).re -
            (η.sz (z₁, s / z₁) * (starRingEnd ℂ s / (starRingEnd ℂ z₁) ^ 2)).re -
            (η.zs (z₁, s / z₁) * (s / z₁ ^ 2)).re) +
            (η.zz (z₁, s / z₁) * ((‖s‖ ^ 2 / ‖z₁‖ ^ 4 : ℝ) : ℂ)).re := by
      funext z₁
      simp [Complex.add_re, Complex.sub_re]
    have hint_12 : IntegrableOn
        (fun z₁ : ℂ => (η.ss (z₁, s / z₁)).re -
          (η.sz (z₁, s / z₁) * (starRingEnd ℂ s / (starRingEnd ℂ z₁) ^ 2)).re) (annulus ‖s‖ 1) :=
      hint_ss.sub hint_sz
    have hint_123 : IntegrableOn
        (fun z₁ : ℂ => (η.ss (z₁, s / z₁)).re -
          (η.sz (z₁, s / z₁) * (starRingEnd ℂ s / (starRingEnd ℂ z₁) ^ 2)).re -
          (η.zs (z₁, s / z₁) * (s / z₁ ^ 2)).re) (annulus ‖s‖ 1) :=
      hint_12.sub hint_zs
    rw [hre_split, integral_add hint_123 hint_zz, integral_sub hint_12 hint_zs,
      integral_sub hint_ss hint_sz]
    -- Apply change of variables to the zz term.
    have hzz_eq :
        (∫ z₁ in annulus ‖s‖ 1, (η.zz (z₁, s / z₁) * ((‖s‖ ^ 2 / ‖z₁‖ ^ 4 : ℝ) : ℂ)).re) =
          ∫ z₂ in annulus ‖s‖ 1, (η.zz (s / z₂, z₂)).re := by
      have hre_zz :
          (fun z₁ : ℂ => (η.zz (z₁, s / z₁) * ((‖s‖ ^ 2 / ‖z₁‖ ^ 4 : ℝ) : ℂ)).re) =
          fun z₁ => (‖s‖ ^ 2 / ‖z₁‖ ^ 4) * (η.zz (z₁, s / z₁)).re := by
        funext z₁
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hre_zz]
      exact snc_zz_change_of_variables hs0 (fun p => (η.zz p).re)
    rw [hzz_eq]
    -- Extend all four integrals from annulus ‖s‖ 1 to openDisk 1.
    have hvan_out : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ ‖s‖ →
        (z, s / z) ∉ openDisk r_supp ×ˢ openDisk r_supp ∧
        (s / z, z) ∉ openDisk r_supp ×ˢ openDisk r_supp := by
      intro z hz hle
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hge1 : 1 ≤ ‖s / z‖ := by rw [norm_div]; exact (one_le_div hz_pos).mpr hle
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := mem_openDisk.mp h.2; linarith
      · have := mem_openDisk.mp h.1; linarith
    rw [setIntegral_annulus_eq_openDisk (fun z hz hle => by
          rw [(hsupp _ (hvan_out z hz hle).1).1]; simp),
        setIntegral_annulus_eq_openDisk (fun z hz hle => by
          rw [(hsupp _ (hvan_out z hz hle).1).2.1]; simp),
        setIntegral_annulus_eq_openDisk (fun z hz hle => by
          rw [(hsupp _ (hvan_out z hz hle).1).2.2.1]; simp),
        setIntegral_annulus_eq_openDisk (fun z hz hle => by
          rw [(hsupp _ (hvan_out z hz hle).2).2.2.2]; simp)]

end NodalTerms

/-- Main theorem of `SNCFiberIntegral.lean`: proof of `SNCFiberIntegralHolderStepProp`. -/
theorem sncFiberIntegralHolderStep_proof : SNCFiberIntegralHolderStepProp := by
  refine ⟨submersion_fiber_integral_isHolderNearZero, ?_⟩
  intro r_supp η hr0 hr1 hss hsz hzs hzz hsupp
  have hholder_all : ∀ γ : ℝ, 0 < γ → γ < 1 → ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ s₁ ∈ openDisk δ, ∀ s₂ ∈ openDisk δ,
        |sncNodalFiberIntegral η s₁ - sncNodalFiberIntegral η s₂| ≤ C * ‖s₁ - s₂‖ ^ γ := by
    intro γ hγ0 hγ1
    obtain ⟨Css, hCss0, hCss⟩ := nodal_ss_lipschitz
      (f := fun p => (η.ss p).re)
      (Complex.reCLM.contDiff.comp hss)
      (fun p hp => by rw [(hsupp p hp).1]; simp)
    obtain ⟨Czz, hCzz0, hCzz⟩ := nodal_ss_lipschitz
      (f := fun p => (η.zz (p.2, p.1)).re)
      (Complex.reCLM.contDiff.comp (hzz.comp (contDiff_snd.prodMk contDiff_fst)))
      (fun p hp => by
        have hp' : (p.2, p.1) ∉ openDisk r_supp ×ˢ openDisk r_supp :=
          fun h => hp ⟨h.2, h.1⟩
        rw [(hsupp _ hp').2.2.2]; simp)
    obtain ⟨Csz, hCsz0, hCsz⟩ := nodal_cross_holder hr1 hγ0 hγ1 hsz
      (fun p hp => (hsupp p hp).2.1)
      (fun s z => starRingEnd ℂ s / (starRingEnd ℂ z) ^ 2)
      (fun s z _ => by rw [norm_div, norm_pow, Complex.norm_conj, Complex.norm_conj])
      (fun s₁ s₂ z _ => by
        rw [← sub_div, ← map_sub, norm_div, norm_pow, Complex.norm_conj, Complex.norm_conj])
      (fun s => continuousOn_const.div ((Complex.continuous_conj.continuousOn).pow 2) fun z hz =>
        pow_ne_zero 2 (star_ne_zero.mpr hz.2))
    obtain ⟨Czs, hCzs0, hCzs⟩ := nodal_cross_holder hr1 hγ0 hγ1 hzs
      (fun p hp => (hsupp p hp).2.2.1)
      (fun s z => s / z ^ 2)
      (fun s z _ => by rw [norm_div, norm_pow])
      (fun s₁ s₂ z _ => by rw [← sub_div, norm_div, norm_pow])
      (fun s => continuousOn_const.div (continuousOn_id.pow 2) fun z hz => pow_ne_zero 2 hz.2)
    refine ⟨1 / 2, by norm_num, Css + Csz + Czs + Czz, by positivity, fun s₁ hs₁ s₂ hs₂ => ?_⟩
    have hs₁_1 : s₁ ∈ openDisk 1 := openDisk_mono (by norm_num : (1 / 2 : ℝ) ≤ 1) hs₁
    have hs₂_1 : s₂ ∈ openDisk 1 := openDisk_mono (by norm_num : (1 / 2 : ℝ) ≤ 1) hs₂
    have hdist_le_1 : ‖s₁ - s₂‖ ≤ 1 := by
      have h1 : ‖s₁‖ < 1 / 2 := mem_openDisk.mp hs₁
      have h2 : ‖s₂‖ < 1 / 2 := mem_openDisk.mp hs₂
      calc ‖s₁ - s₂‖ ≤ ‖s₁‖ + ‖s₂‖ := norm_sub_le s₁ s₂
        _ ≤ 1 := by linarith
    have hpow_le : ‖s₁ - s₂‖ ≤ ‖s₁ - s₂‖ ^ γ := by
      by_cases h0 : ‖s₁ - s₂‖ = 0
      · rw [h0, Real.zero_rpow (ne_of_gt hγ0)]
      · have hpos : 0 < ‖s₁ - s₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hdist_le_1 hγ1.le
    rw [sncNodalFiberIntegral_decomp hr1 hss hsz hzs hzz hsupp hs₁_1,
      sncNodalFiberIntegral_decomp hr1 hss hsz hzs hzz hsupp hs₂_1]
    have h1 := hCss s₁ hs₁_1 s₂ hs₂_1
    have h2 := hCsz s₁ hs₁_1 s₂ hs₂_1
    have h3 := hCzs s₁ hs₁_1 s₂ hs₂_1
    have h4 := hCzz s₁ hs₁_1 s₂ hs₂_1
    have halg :
        ∀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ,
          |(a₁ - b₁ - c₁ + d₁) - (a₂ - b₂ - c₂ + d₂)| ≤
            |a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂| + |d₁ - d₂| := by
      intro a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂
      have heq : (a₁ - b₁ - c₁ + d₁) - (a₂ - b₂ - c₂ + d₂) =
          (a₁ - a₂) + (-(b₁ - b₂)) + (-(c₁ - c₂)) + (d₁ - d₂) := by ring
      rw [heq]
      have t1 := abs_add_le ((a₁ - a₂) + (-(b₁ - b₂)) + (-(c₁ - c₂))) (d₁ - d₂)
      have t2 := abs_add_le ((a₁ - a₂) + (-(b₁ - b₂))) (-(c₁ - c₂))
      have t3 := abs_add_le (a₁ - a₂) (-(b₁ - b₂))
      rw [abs_neg] at t2 t3
      linarith
    have h1' : |(∫ z in openDisk 1, (η.ss (z, s₁ / z)).re) -
        (∫ z in openDisk 1, (η.ss (z, s₂ / z)).re)| ≤ Css * ‖s₁ - s₂‖ ^ γ :=
      le_trans h1 (mul_le_mul_of_nonneg_left hpow_le hCss0)
    dsimp only at h4
    have h4' : |(∫ z in openDisk 1, (η.zz (s₁ / z, z)).re) -
        (∫ z in openDisk 1, (η.zz (s₂ / z, z)).re)| ≤ Czz * ‖s₁ - s₂‖ ^ γ :=
      le_trans h4 (mul_le_mul_of_nonneg_left hpow_le hCzz0)
    exact le_trans (halg _ _ _ _ _ _ _ _) (by linarith)
  refine ⟨hholder_all, ?_⟩
  obtain ⟨δ, hδ, C, hC, hbd⟩ := hholder_all (1 / 2) (by norm_num) (by norm_num)
  exact ⟨δ, hδ, C, 1 / 2, hC, by norm_num, fun s₁ s₂ hs₁ hs₂ => hbd s₁ hs₁ s₂ hs₂⟩

end ArchimedeanHeightPairing.NonHolder.AppendixC
