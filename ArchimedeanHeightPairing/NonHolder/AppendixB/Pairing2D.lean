module

public import ArchimedeanHeightPairing.NonHolder.AppendixB.LogPolar

@[expose] public section
noncomputable section

/-!
# The Green potential and exact integral on the Tate model
-/

set_option autoImplicit false

namespace ArchimedeanHeightPairing.NonHolder.AppendixB

open ArchimedeanHeightPairing.NonHolder.Core
open MeasureTheory Set Filter Metric
open scoped ContDiff Real Topology

section MainPropositions

/-- **Proposition B.2 Proof Steps**: 1D antiderivative properties, vanishing integrals on
`tateFundamentalAnnulus` and `cStar`, and explicit smooth periodic fiber potential `φ_s`. -/
theorem propB2PotentialAndIntegrabilityStep_proof :
    PropB2PotentialAndIntegrabilityStepProp := by
  intro n r₁ r₂ ε a hn hr₁ hr hε_pos hε_lt1 hε_pow ha
  have hr₁_pos : 0 < r₁ := by linarith
  have hlog_lt : Real.log r₁ < Real.log r₂ := Real.log_lt_log hr₁_pos hr
  refine ⟨⟨contDiff_secondAntideriv ha, deriv_deriv_secondAntideriv ha,
    fun x hx => secondAntideriv_eq_zero_of_le ha hx,
    fun x hx => secondAntideriv_eq_neg_firstMoment_of_ge ha hx⟩, ?_, ?_, ?_⟩
  -- 1. Integral of α_a on tateFundamentalAnnulus r₁ n s vanishes
  · intro s hs
    have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs.2
    have hsn_lt : ‖s‖ ^ n < r₁ / r₂ :=
      lt_of_lt_of_le (pow_lt_pow_left₀ (mem_openDisk.mp hs.1) hs_pos.le (by omega)) hε_pow
    have hR_gt : r₂ < r₁ * (‖s‖ ^ n)⁻¹ := by
      have hsn_pos : 0 < ‖s‖ ^ n := pow_pos hs_pos n
      rw [lt_mul_inv_iff₀ hsn_pos, mul_comm, ← lt_div_iff₀ (by linarith : 0 < r₂)]
      exact hsn_lt
    have hAnn_sub : annulus r₁ r₂ ⊆ tateFundamentalAnnulus r₁ n s := fun ζ hζ =>
      ⟨hζ.1.le, lt_trans hζ.2 hR_gt⟩
    have hpol := polar_pairing_integral_eq hr₁ hr (F := fun _ => (1 : ℝ)) continuousOn_const ha
      hAnn_sub
    have h1 : (∫ ζ in tateFundamentalAnnulus r₁ n s,
        a (Real.log ‖ζ‖) / (4 * Real.pi * ‖ζ‖ ^ 2)) =
        ∫ ζ in tateFundamentalAnnulus r₁ n s,
          (1 : ℝ) * (a (Real.log ‖ζ‖) / (4 * Real.pi * ‖ζ‖ ^ 2)) := by simp
    rw [h1, hpol]
    simp [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      ← integral_eq_intervalIntegral_of_tsupport_subset hlog_lt.le ha.2.2.1, ha.2.2.2]
  -- 2. Integral of α_a on cStar vanishes
  · have hAnn_sub : annulus r₁ r₂ ⊆ cStar := fun ζ hζ =>
      norm_pos_iff.mp (lt_trans hr₁_pos hζ.1)
    have hpol := polar_pairing_integral_eq hr₁ hr (F := fun _ => (1 : ℝ)) (S := cStar)
      continuousOn_const ha hAnn_sub
    have h1 : (∫ ζ in cStar, a (Real.log ‖ζ‖) / (4 * Real.pi * ‖ζ‖ ^ 2)) =
        ∫ ζ in cStar, (1 : ℝ) * (a (Real.log ‖ζ‖) / (4 * Real.pi * ‖ζ‖ ^ 2)) := by simp
    rw [h1, hpol]
    simp [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      ← integral_eq_intervalIntegral_of_tsupport_subset hlog_lt.le ha.2.2.1, ha.2.2.2]
  -- 3. Explicit smooth (s^n)^ℤ-invariant fiber potential φ_s
  · intro s hs
    have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs.2
    have hsn_pos : 0 < ‖s‖ ^ n := pow_pos hs_pos n
    have hsn_lt : ‖s‖ ^ n < r₁ / r₂ :=
      lt_of_lt_of_le (pow_lt_pow_left₀ (mem_openDisk.mp hs.1) hs_pos.le (by omega)) hε_pow
    have hR_gt : r₂ < r₁ * (‖s‖ ^ n)⁻¹ := by
      rw [lt_mul_inv_iff₀ hsn_pos, mul_comm, ← lt_div_iff₀ (by linarith : 0 < r₂)]
      exact hsn_lt
    set L : ℝ := (n : ℝ) * Real.log (‖s‖⁻¹)
    set x₁ : ℝ := Real.log r₁
    set phi : ℝ → ℝ := fun x => -secondAntideriv a x - (firstMoment a / L) * (x - x₁)
    set φ_s : ℂ → ℝ := fun ζ => periodicLift x₁ L phi (Real.log ‖ζ‖)
    have hL_pos : 0 < L := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hs_lt1 : ‖s‖ < 1 := lt_trans (mem_openDisk.mp hs.1) hε_lt1
      exact mul_pos hn_pos (Real.log_pos ((one_lt_inv₀ hs_pos).mpr hs_lt1))
    have hL_gt : Real.log r₂ < x₁ + L := by
      have hlogR : Real.log (r₁ * (‖s‖ ^ n)⁻¹) = x₁ + L := by
        rw [Real.log_mul hr₁_pos.ne' (inv_ne_zero hsn_pos.ne'), Real.log_inv, Real.log_pow]
        dsimp only [x₁, L]
        rw [Real.log_inv]
        ring
      rw [← hlogR]
      exact Real.log_lt_log (by linarith) hR_gt
    obtain ⟨hper_cinf, hper_d2⟩ := contDiff_and_second_deriv_periodicLift hr₁ hr ha hL_gt
    refine ⟨fun ζ hζ => ⟨hζ.1.le, lt_trans hζ.2 hR_gt⟩, ?_, ?_, ?_⟩
    · exact hper_cinf.comp_contDiffOn contDiffOn_log_norm_cStar
    · intro ζ hζ
      dsimp only [φ_s]
      have hlog_mul : Real.log ‖s ^ n * ζ‖ = Real.log ‖ζ‖ - L := by
        rw [norm_mul, norm_pow, Real.log_mul hsn_pos.ne' (norm_ne_zero_iff.mpr hζ), Real.log_pow]
        dsimp only [L]
        rw [Real.log_inv]
        ring
      rw [hlog_mul, periodicLift_sub_period x₁ L hL_pos.ne']
    · intro ζ hζ
      rw [ddcDensity1D_radial_log hper_cinf hζ, hper_d2 (Real.log ‖ζ‖)]

/-- **Proposition B.2 (`prop:non_holder_example`) & Remark B.3 (`rmk:local_vs_global_forms`)**. -/
theorem propNonHolderExample_proof : PropNonHolderExampleProp := by
  refine ⟨?_, fun r₁ r₂ hr₁ hr => exists_nonneg_bump_witness hr₁ hr⟩
  intro n r₁ r₂ ε a b hn hr₁ hr hε_pos hε_lt1 hε_pow ha hb
  have hr₁_pos : 0 < r₁ := by linarith
  have hlog_lt : Real.log r₁ < Real.log r₂ := Real.log_lt_log hr₁_pos hr
  have hstep := propB2PotentialAndIntegrabilityStep_proof n r₁ r₂ ε a hn hr₁ hr hε_pos hε_lt1
    hε_pow ha
  -- 1. Existence of fiber potential φ_s for each s ∈ puncturedDisk ε
  have hexists : ∀ s ∈ puncturedDisk ε, ∃ φ : ℂ → ℝ, IsTateFiberPotential r₁ n a s φ := by
    intro s hs
    exact ⟨_, (hstep.2.2.2 s hs).2⟩
  -- 2. Exact pairing formula for EVERY solution φ of IsTateFiberPotential r₁ n a s φ
  have hexact : ∀ s ∈ puncturedDisk ε, ∀ φ : ℂ → ℝ, IsTateFiberPotential r₁ n a s φ →
      tateFiberPairingIntegral r₁ n b s φ =
        pairingConst a b -
          (firstMoment a * firstMoment b) / (2 * (n : ℝ)) * (1 / Real.log (‖s‖⁻¹)) := by
    intro s hs φ hφ
    have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs.2
    have hs_lt1 : ‖s‖ < 1 := lt_trans (mem_openDisk.mp hs.1) hε_lt1
    have hsn_pos : 0 < ‖s‖ ^ n := pow_pos hs_pos n
    have hsn_lt : ‖s‖ ^ n < r₁ / r₂ :=
      lt_of_lt_of_le (pow_lt_pow_left₀ (mem_openDisk.mp hs.1) hs_pos.le (by omega)) hε_pow
    have hR_gt : r₂ < r₁ * (‖s‖ ^ n)⁻¹ := by
      rw [lt_mul_inv_iff₀ hsn_pos, mul_comm, ← lt_div_iff₀ (by linarith : 0 < r₂)]
      exact hsn_lt
    set L : ℝ := (n : ℝ) * Real.log (‖s‖⁻¹)
    set x₁ : ℝ := Real.log r₁
    set phi : ℝ → ℝ := fun x => -secondAntideriv a x - (firstMoment a / L) * (x - x₁)
    set φ_s : ℂ → ℝ := fun ζ => periodicLift x₁ L phi (Real.log ‖ζ‖)
    have hL_pos : 0 < L := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      exact mul_pos hn_pos (Real.log_pos ((one_lt_inv₀ hs_pos).mpr hs_lt1))
    have hL_gt : Real.log r₂ < x₁ + L := by
      have hlogR : Real.log (r₁ * (‖s‖ ^ n)⁻¹) = x₁ + L := by
        rw [Real.log_mul hr₁_pos.ne' (inv_ne_zero hsn_pos.ne'), Real.log_inv, Real.log_pow]
        dsimp only [x₁, L]; rw [Real.log_inv]; ring
      rw [← hlogR]; exact Real.log_lt_log (by linarith) hR_gt
    have hφs : IsTateFiberPotential r₁ n a s φ_s := (hstep.2.2.2 s hs).2
    have hAnn_sub : annulus r₁ r₂ ⊆ tateFundamentalAnnulus r₁ n s := (hstep.2.2.2 s hs).1
    -- Difference u = φ - φ_s is smooth, s^n-invariant, and harmonic on cStar
    let u : ℂ → ℝ := fun ζ => φ ζ - φ_s ζ
    have hu_cinf : ContDiffOn ℝ ∞ u cStar := hφ.1.sub hφs.1
    have hu_inv : ∀ ζ ∈ cStar, u (s ^ n * ζ) = u ζ := fun ζ hζ => by
      dsimp only [u]; rw [hφ.2.1 ζ hζ, hφs.2.1 ζ hζ]
    have hu_harm : ∀ ζ ∈ cStar, ddcDensity1D u ζ = 0 := by
      intro ζ hζ
      have hφ_c2 : ContDiffAt ℝ 2 φ ζ :=
        (hφ.1.contDiffAt (isOpen_ne.mem_nhds hζ)).of_le (by simp)
      have hφs_c2 : ContDiffAt ℝ 2 φ_s ζ :=
        (hφs.1.contDiffAt (isOpen_ne.mem_nhds hζ)).of_le (by simp)
      have hlap_sub : planarLaplacian u ζ = planarLaplacian φ ζ - planarLaplacian φ_s ζ := by
        have hdf_ev : fderiv ℝ u =ᶠ[𝓝 ζ] fun w => fderiv ℝ φ w - fderiv ℝ φ_s w := by
          filter_upwards [isOpen_ne.mem_nhds hζ] with w hw
          have h1 := ((hφ.1.contDiffAt (isOpen_ne.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
          have h2 := ((hφs.1.contDiffAt (isOpen_ne.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
          exact (h1.sub h2).fderiv
        have hf2_eq : fderiv ℝ (fderiv ℝ u) ζ =
            fderiv ℝ (fderiv ℝ φ) ζ - fderiv ℝ (fderiv ℝ φ_s) ζ := by
          rw [hdf_ev.fderiv_eq]
          have hd1 := ((hφ_c2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
          have hd2 := ((hφs_c2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
          exact (hd1.sub hd2).fderiv
        unfold planarLaplacian
        rw [hf2_eq]
        simp only [FunLike.coe_sub, Pi.sub_apply]
        ring
      unfold ddcDensity1D
      rw [hlap_sub, mul_sub]
      have h1 := hφ.2.2 ζ hζ
      have h2 := hφs.2.2 ζ hζ
      unfold ddcDensity1D at h1 h2
      rw [h1, h2, sub_self]
    obtain ⟨C₀, hC₀⟩ := circleAvg_const_of_harmonic_invariant hn hs.2 hs_lt1 hu_cinf hu_inv hu_harm
    -- Apply polar pairing formula to φ
    unfold tateFiberPairingIntegral
    rw [polar_pairing_integral_eq hr₁ hr hφ.1.continuousOn hb hAnn_sub]
    -- Rewrite circle integral of φ as C₀ + 2π * phi(x) on [log r₁, log r₂]
    have havg_eq : ∀ x ∈ Set.uIcc (Real.log r₁) (Real.log r₂),
        (∫ θ in (-Real.pi)..(Real.pi), φ (logPolar x θ)) = C₀ + (2 * Real.pi) * phi x := by
      intro x hx
      rw [Set.uIcc_of_le hlog_lt.le] at hx
      have hφ_split : (fun θ : ℝ => φ (logPolar x θ)) =
          (fun θ : ℝ => u (logPolar x θ) + phi x) := by
        funext θ
        have hφs_val : φ_s (logPolar x θ) = phi x := by
          dsimp only [φ_s]
          rw [log_norm_logPolar]
          exact periodicLift_eq_on_Ico hL_pos phi hx.1 (lt_of_le_of_lt hx.2 hL_gt)
        dsimp only [u]
        linarith
      rw [hφ_split]
      have hu_cont_θ : Continuous (fun θ : ℝ => u (logPolar x θ)) :=
        hu_cinf.continuousOn.comp_continuous
          (Complex.continuous_exp.comp
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
          (fun θ => logPolar_ne_zero x θ)
      rw [intervalIntegral.integral_add (hu_cont_θ.intervalIntegrable _ _) intervalIntegrable_const,
        hC₀ x, intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hint_eq :
        (∫ x in (Real.log r₁)..(Real.log r₂),
          (∫ θ in (-Real.pi)..(Real.pi), φ (logPolar x θ)) * b x) =
        ∫ x in (Real.log r₁)..(Real.log r₂), (C₀ + (2 * Real.pi) * phi x) * b x :=
      intervalIntegral.integral_congr (fun x hx => by rw [havg_eq x hx])
    rw [hint_eq]
    -- Expand and integrate term by term
    have hF_cont : Continuous (secondAntideriv a) := (contDiff_secondAntideriv ha).continuous
    have hb_cont : Continuous b := zeroMeanBump_continuous hb
    have h1_int : IntervalIntegrable (fun x : ℝ => C₀ * b x) volume (Real.log r₁) (Real.log r₂) :=
      (continuous_const.mul hb_cont).intervalIntegrable _ _
    have h2_int : IntervalIntegrable (fun x : ℝ => secondAntideriv a x * b x) volume
        (Real.log r₁) (Real.log r₂) :=
      (hF_cont.mul hb_cont).intervalIntegrable _ _
    have h3_int : IntervalIntegrable (fun x : ℝ => x * b x) volume (Real.log r₁) (Real.log r₂) :=
      (continuous_id.mul hb_cont).intervalIntegrable _ _
    have h4_int : IntervalIntegrable (fun x : ℝ => b x) volume (Real.log r₁) (Real.log r₂) :=
      hb_cont.intervalIntegrable _ _
    have hexpand : ∀ x : ℝ, (C₀ + (2 * Real.pi) * phi x) * b x =
        (C₀ * b x + (-(2 * Real.pi)) * (secondAntideriv a x * b x)) +
          ((-(2 * Real.pi * (firstMoment a / L))) * (x * b x) +
            (2 * Real.pi * (firstMoment a / L) * x₁) * b x) := by
      intro x; dsimp only [phi]; ring
    simp_rw [hexpand]
    rw [intervalIntegral.integral_add (h1_int.add (h2_int.const_mul _))
        ((h3_int.const_mul _).add (h4_int.const_mul _)),
      intervalIntegral.integral_add h1_int (h2_int.const_mul _),
      intervalIntegral.integral_add (h3_int.const_mul _) (h4_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hFb_eq : (∫ x in (Real.log r₁)..(Real.log r₂), secondAntideriv a x * b x) =
        ∫ x : ℝ, secondAntideriv a x * b x :=
      (integral_eq_intervalIntegral_of_tsupport_subset hlog_lt.le
        ((tsupport_mul_subset_right (f := secondAntideriv a) (g := b)).trans hb.2.2.1)).symm
    have hxb_eq : (∫ x in (Real.log r₁)..(Real.log r₂), x * b x) = firstMoment b :=
      (integral_eq_intervalIntegral_of_tsupport_subset hlog_lt.le
        ((tsupport_mul_subset_right (f := fun x : ℝ => x) (g := b)).trans hb.2.2.1)).symm
    have hb_eq : (∫ x in (Real.log r₁)..(Real.log r₂), b x) = 0 := by
      rw [← integral_eq_intervalIntegral_of_tsupport_subset hlog_lt.le hb.2.2.1, hb.2.2.2]
    rw [hFb_eq, hxb_eq, hb_eq]
    unfold pairingConst
    dsimp only [L]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlog_ne : Real.log (‖s‖⁻¹) ≠ 0 :=
      (Real.log_pos ((one_lt_inv₀ hs_pos).mpr hs_lt1)).ne'
    field_simp [Real.pi_ne_zero, hn_ne, hlog_ne]
    ring
  -- 3. Regularity of P: ContinuousOn, IsLogHolderNearZero, and non-Hölder when M_a M_b ≠ 0
  refine ⟨hexists, hexact, ?_, ?_⟩
  · set c : ℝ := -(firstMoment a * firstMoment b) / (2 * (n : ℝ))
    let P : ℂ → ℝ := fun s =>
      if s = 0 then pairingConst a b
      else pairingConst a b -
        (firstMoment a * firstMoment b) / (2 * (n : ℝ)) * (1 / Real.log (‖s‖⁻¹))
    let P_mod : ℂ → ℝ := fun s => pairingConst a b + c * logHolderModulus ‖s‖
    have hP_eq : ∀ s ∈ openDisk ε, P s = P_mod s := by
      intro s hs
      dsimp only [P, P_mod, c]
      by_cases hs0 : s = 0
      · simp [hs0, logHolderModulus_zero]
      · simp only [hs0, ↓reduceIte]
        have hpos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
        have hlt1 : ‖s‖ < 1 := lt_trans (mem_openDisk.mp hs) hε_lt1
        rw [logHolderModulus_of_mem hpos hlt1]
        ring
    have hP_mod_lh : IsLogHolderNearZero P_mod := by
      have h1 : IsLogHolderNearZero (fun _ : ℂ => pairingConst a b) :=
        ArchimedeanHeightPairing.NonHolder.Modulus.isLogHolderNearZero_const _
      have h2 : IsLogHolderNearZero (fun s : ℂ => c * logHolderModulus ‖s‖) := by
        by_cases hc : c = 0
        · simp only [hc, zero_mul]
          exact ArchimedeanHeightPairing.NonHolder.Modulus.isLogHolderNearZero_const 0
        · exact (ArchimedeanHeightPairing.NonHolder.logModulusConcaveAndCoordStep_proof.2.1 c hc).1
      exact ArchimedeanHeightPairing.NonHolder.Modulus.isLogHolderNearZero_add h1 h2
    have hP_lh : IsLogHolderNearZero P := by
      rcases hP_mod_lh with ⟨δ, hδ_pos, hδ_lt1, C, hC, hbound⟩
      refine ⟨min δ ε, lt_min hδ_pos hε_pos, lt_of_le_of_lt (min_le_left _ _) hδ_lt1, C, hC, ?_⟩
      intro s s' hs hs'
      rw [hP_eq s (openDisk_mono (min_le_right _ _) hs),
        hP_eq s' (openDisk_mono (min_le_right _ _) hs')]
      exact hbound s s' (openDisk_mono (min_le_left _ _) hs) (openDisk_mono (min_le_left _ _) hs')
    have hP_cont : ContinuousOn P (openDisk ε) := by
      intro s hs
      by_cases hs0 : s = 0
      · subst hs0
        -- Continuity at 0 follows directly from IsLogHolderNearZero P and logHolderModulus → 0
        rw [Metric.continuousWithinAt_iff]
        intro η hη
        rcases hP_lh with ⟨δ, hδ_pos, hδ_lt1, C, hC, hbound⟩
        set M : ℝ := max C 1
        have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
        set ρ : ℝ := min δ (Real.exp (-(2 * M / η)))
        have hρ_pos : 0 < ρ := lt_min hδ_pos (Real.exp_pos _)
        refine ⟨ρ, hρ_pos, fun y _ hy => ?_⟩
        rw [dist_zero_right] at hy
        rw [Real.dist_eq]
        have hy_δ : y ∈ openDisk δ :=
          mem_openDisk.mpr (lt_of_lt_of_le hy (min_le_left _ _))
        have hle := hbound y 0 hy_δ (zero_mem_openDisk hδ_pos)
        rw [sub_zero] at hle
        by_cases hy0 : y = 0
        · subst hy0; simpa [logHolderModulus_zero] using hη
        · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
          have hy_lt1 : ‖y‖ < 1 := lt_trans (mem_openDisk.mp hy_δ) hδ_lt1
          rw [logHolderModulus_of_mem hy_pos hy_lt1] at hle
          have hy_exp : ‖y‖ < Real.exp (-(2 * M / η)) :=
            lt_of_lt_of_le hy (min_le_right _ _)
          have hlog_gt : 2 * M / η < Real.log (‖y‖⁻¹) := by
            rw [Real.log_inv]
            have h := Real.log_lt_log hy_pos hy_exp
            rw [Real.log_exp] at h
            linarith
          have hlog_pos : 0 < Real.log (‖y‖⁻¹) := lt_trans (by positivity) hlog_gt
          have hinv_lt : 1 / Real.log (‖y‖⁻¹) < η / (2 * M) := by
            rw [div_lt_div_iff₀ hlog_pos (by positivity)]
            rw [div_lt_iff₀ hη] at hlog_gt
            linarith
          calc
            |P y - P 0| ≤ C * (1 / Real.log (‖y‖⁻¹)) := hle
            _ ≤ M * (1 / Real.log (‖y‖⁻¹)) :=
              mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)
            _ < M * (η / (2 * M)) := mul_lt_mul_of_pos_left hinv_lt hM_pos
            _ = η / 2 := by field_simp [hM_pos.ne']
            _ < η := half_lt_self hη
      · have hopen_p : IsOpen (puncturedDisk ε) := Metric.isOpen_ball.sdiff isClosed_singleton
        have hEv : P =ᶠ[𝓝 s] (fun z : ℂ =>
            pairingConst a b -
              (firstMoment a * firstMoment b) / (2 * (n : ℝ)) * (1 / Real.log (‖z‖⁻¹))) := by
          filter_upwards [hopen_p.mem_nhds ⟨hs, hs0⟩] with z hz
          have hz0 : z ≠ 0 := hz.2
          simp only [P, hz0, ↓reduceIte]
        have hnorm_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
        have hnorm_lt1 : ‖s‖ < 1 := lt_trans (mem_openDisk.mp hs) hε_lt1
        have hlog_ne : Real.log (‖s‖⁻¹) ≠ 0 :=
          (Real.log_pos ((one_lt_inv₀ hnorm_pos).mpr hnorm_lt1)).ne'
        have hcont_rhs : ContinuousAt (fun z : ℂ =>
            pairingConst a b -
              (firstMoment a * firstMoment b) / (2 * (n : ℝ)) * (1 / Real.log (‖z‖⁻¹))) s := by
          refine continuousAt_const.sub (continuousAt_const.mul (continuousAt_const.div ?_ hlog_ne))
          have hinv_cont : ContinuousAt (fun z : ℂ => ‖z‖⁻¹) s :=
            continuousAt_id.norm.inv₀ hnorm_pos.ne'
          exact ContinuousAt.comp (g := Real.log) (Real.continuousAt_log (inv_ne_zero hnorm_pos.ne'))
            hinv_cont
        exact (hcont_rhs.congr hEv.symm).continuousWithinAt
    refine ⟨hP_cont, hP_lh, ?_⟩
    intro hM_ne
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc_ne : c ≠ 0 := by
      dsimp only [c]
      exact div_ne_zero (neg_ne_zero.mpr hM_ne) (mul_ne_zero two_ne_zero hn_ne)
    have hnot_at_mod : ¬ IsHolderAtZero P_mod := by
      have h1 : IsHolderAtZero (fun _ : ℂ => pairingConst a b) :=
        ⟨1, zero_lt_one, 0, 1, le_rfl, zero_lt_one, fun _ _ => by simp⟩
      have h2 : ¬ IsHolderAtZero (fun s : ℂ => c * logHolderModulus ‖s‖) :=
        ArchimedeanHeightPairing.NonHolder.Modulus.not_isHolderAtZero_const_mul_logHolderModulus hc_ne
      exact ArchimedeanHeightPairing.NonHolder.Modulus.not_isHolderAtZero_add_of_left h1 h2
    have hnot_at : ¬ IsHolderAtZero P := by
      intro hP_at
      apply hnot_at_mod
      rcases hP_at with ⟨δ, hδ_pos, C, γ, hC, hγ, hbound⟩
      refine ⟨min δ ε, lt_min hδ_pos hε_pos, C, γ, hC, hγ, fun s hs => ?_⟩
      rw [← hP_eq s (openDisk_mono (min_le_right _ _) hs),
        ← hP_eq 0 (zero_mem_openDisk hε_pos)]
      exact hbound s (openDisk_mono (min_le_left _ _) hs)
    exact ⟨hnot_at, ArchimedeanHeightPairing.NonHolder.Modulus.not_isHolderNearZero_of_not_isHolderAtZero hnot_at⟩
  -- 4. Remark B.3 cutoff invariance on puncturedDisk ε'
  · intro ε' ρ _ _ _ _ hρ s hs φ _
    have h1 : ρ s = 1 := hρ s (puncturedDisk_subset_openDisk ε' hs)
    simp [tateFiberPairingIntegral, h1]

end MainPropositions

end ArchimedeanHeightPairing.NonHolder.AppendixB
