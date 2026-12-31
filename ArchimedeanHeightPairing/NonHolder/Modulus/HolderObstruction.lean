module

public import ArchimedeanHeightPairing.NonHolder.Modulus.LogConcavity
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section
noncomputable section

/-!
# Failure of Hölder regularity and analytic changes of coordinate
-/

set_option autoImplicit false

namespace ArchimedeanHeightPairing.NonHolder.Modulus

open Set Filter
open scoped Real Topology
open ArchimedeanHeightPairing.NonHolder.Core

/-! ### 1. Non-Hölder Obstruction and Stability Under Hölder Perturbations -/

lemma sq_div_four_le_exp {y : ℝ} (hy : 0 ≤ y) : y ^ 2 / 4 ≤ Real.exp y := by
  have h1 : y / 2 ≤ Real.exp (y / 2) := by linarith [Real.add_one_le_exp (y / 2)]
  have h2 : (y / 2) ^ 2 ≤ (Real.exp (y / 2)) ^ 2 := by nlinarith
  have hexp : (Real.exp (y / 2)) ^ 2 = Real.exp y := by
    rw [sq, ← Real.exp_add]
    ring_nf
  rw [hexp] at h2
  linarith

lemma not_isHolderAtZero_const_mul_logHolderModulus {c : ℝ} (hc : c ≠ 0) :
    ¬ IsHolderAtZero (fun s : ℂ => c * logHolderModulus ‖s‖) := by
  rintro ⟨δ, hδ, C, γ, hC, hγ, hbound⟩
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  set x0 : ℝ := max (max (-Real.log (min δ 1)) 0) (4 * C / (|c| * γ ^ 2)) + 1
  have hx0_pos : 0 < x0 := by
    have : 0 ≤ max (max (-Real.log (min δ 1)) 0) (4 * C / (|c| * γ ^ 2)) :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    linarith
  have hx0_gt_log : -Real.log (min δ 1) < x0 := by
    have : -Real.log (min δ 1) ≤ max (max (-Real.log (min δ 1)) 0) (4 * C / (|c| * γ ^ 2)) :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    linarith
  have hx0_gt_ratio : 4 * C / (|c| * γ ^ 2) < x0 := by
    have : 4 * C / (|c| * γ ^ 2) ≤ max (max (-Real.log (min δ 1)) 0) (4 * C / (|c| * γ ^ 2)) :=
      le_max_right _ _
    linarith
  set r : ℝ := Real.exp (-x0)
  have hr_pos : 0 < r := Real.exp_pos (-x0)
  have hr_lt_min : r < min δ 1 := by
    have hmin_pos : 0 < min δ 1 := lt_min hδ one_pos
    rw [← Real.exp_log hmin_pos]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hr_lt_δ : r < δ := lt_of_lt_of_le hr_lt_min (min_le_left _ _)
  have hr_lt_1 : r < 1 := lt_of_lt_of_le hr_lt_min (min_le_right _ _)
  have hmem : (r : ℂ) ∈ openDisk δ := by
    rw [mem_openDisk, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
    exact hr_lt_δ
  have hb := hbound (r : ℂ) hmem
  have hnorm_r : ‖(r : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
  dsimp only at hb
  rw [hnorm_r, norm_zero, logHolderModulus_zero, mul_zero, sub_zero, abs_mul] at hb
  rw [logHolderModulus_of_mem hr_pos hr_lt_1, abs_of_pos (div_pos one_pos
    (Real.log_pos ((one_lt_inv₀ hr_pos).mpr hr_lt_1)))] at hb
  have hlog_inv : Real.log r⁻¹ = x0 := by
    simp [r, Real.log_inv, Real.log_exp]
  rw [hlog_inv] at hb
  have hr_rpow : r ^ γ = (Real.exp (γ * x0))⁻¹ := by
    rw [← Real.exp_neg, Real.rpow_def_of_pos hr_pos]
    congr 1
    simp only [r, Real.log_exp]
    ring
  rw [hr_rpow] at hb
  have hexp_pos : 0 < Real.exp (γ * x0) := Real.exp_pos (γ * x0)
  have hmul : |c| * Real.exp (γ * x0) ≤ C * x0 := by
    have h1 : |c| / x0 ≤ C / Real.exp (γ * x0) := by
      simpa [mul_one_div, div_eq_mul_inv] using hb
    rwa [div_le_div_iff₀ hx0_pos hexp_pos] at h1
  have hquad : (γ * x0) ^ 2 / 4 ≤ Real.exp (γ * x0) :=
    sq_div_four_le_exp (le_of_lt (mul_pos hγ hx0_pos))
  have hcontra : |c| * ((γ * x0) ^ 2 / 4) ≤ C * x0 :=
    le_trans (mul_le_mul_of_nonneg_left hquad (le_of_lt hc_pos)) hmul
  have hden_pos : 0 < |c| * γ ^ 2 := mul_pos hc_pos (sq_pos_of_pos hγ)
  have hx0_le : x0 ≤ 4 * C / (|c| * γ ^ 2) := by
    rw [le_div_iff₀ hden_pos]
    have hstep : x0 * (|c| * γ ^ 2) * x0 ≤ (4 * C) * x0 := by linarith
    exact le_of_mul_le_mul_right hstep hx0_pos
  linarith

lemma not_isHolderNearZero_const_mul_logHolderModulus {c : ℝ} (hc : c ≠ 0) :
    ¬ IsHolderNearZero (fun s : ℂ => c * logHolderModulus ‖s‖) :=
  fun h => not_isHolderAtZero_const_mul_logHolderModulus hc (isHolderAtZero_of_isHolderNearZero h)

lemma not_isHolderAtZero_add_of_left {f g : ℂ → ℝ} (hf : IsHolderAtZero f)
    (hg : ¬ IsHolderAtZero g) : ¬ IsHolderAtZero (fun s => f s + g s) := by
  intro hsum
  apply hg
  have : (fun s => (f s + g s) - f s) = g := by ext s; ring
  rw [← this]
  exact isHolderAtZero_sub hsum hf

lemma not_isHolderAtZero_add_of_right {f g : ℂ → ℝ} (hf : ¬ IsHolderAtZero f)
    (hg : IsHolderAtZero g) : ¬ IsHolderAtZero (fun s => f s + g s) := by
  have : (fun s => f s + g s) = (fun s => g s + f s) := by ext s; ring
  rw [this]
  exact not_isHolderAtZero_add_of_left hg hf

lemma not_isHolderAtZero_sub_of_right {f g : ℂ → ℝ} (hf : ¬ IsHolderAtZero f)
    (hg : IsHolderAtZero g) : ¬ IsHolderAtZero (fun s => f s - g s) := by
  simpa [sub_eq_add_neg] using not_isHolderAtZero_add_of_right hf (isHolderAtZero_neg hg)

lemma not_isHolderAtZero_sub_of_left {f g : ℂ → ℝ} (hf : IsHolderAtZero f)
    (hg : ¬ IsHolderAtZero g) : ¬ IsHolderAtZero (fun s => f s - g s) := by
  intro hsub
  apply hg
  have : (fun s => f s - (f s - g s)) = g := by ext s; ring
  rw [← this]
  exact isHolderAtZero_sub hf hsub

lemma not_isHolderNearZero_of_not_isHolderAtZero {f : ℂ → ℝ} (hf : ¬ IsHolderAtZero f) :
    ¬ IsHolderNearZero f :=
  fun h => hf (isHolderAtZero_of_isHolderNearZero h)

/-! ### 2. Local Biholomorphic Coordinate Invariance -/

/-- Local bi-Lipschitz bounds and local right-inverse near `0` for a holomorphic function `sTilde`
with `sTilde 0 = 0` and `deriv sTilde 0 ≠ 0`. -/
lemma holomorphic_coord_biLipschitz {sTilde : ℂ → ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsTilde : DifferentiableOn ℂ sTilde (openDisk r₀)) (h0 : sTilde 0 = 0)
    (hderiv : deriv sTilde 0 ≠ 0) :
    ∃ (ρ ρ' : ℝ) (sInv : ℂ → ℂ),
      0 < ρ ∧ ρ ≤ r₀ ∧ 0 < ρ' ∧
      (∀ s s' : ℂ, s ∈ openDisk ρ → s' ∈ openDisk ρ →
        (‖deriv sTilde 0‖ / 2) * ‖s - s'‖ ≤ ‖sTilde s - sTilde s'‖ ∧
        ‖sTilde s - sTilde s'‖ ≤ (3 / 2 * ‖deriv sTilde 0‖) * ‖s - s'‖) ∧
      (∀ w ∈ openDisk ρ', sInv w ∈ openDisk ρ ∧ sTilde (sInv w) = w) ∧
      sInv 0 = 0 := by
  set a := deriv sTilde 0
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr hderiv
  have hana : AnalyticAt ℂ sTilde 0 :=
    hsTilde.analyticAt (Metric.isOpen_ball.mem_nhds (zero_mem_openDisk hr₀))
  have hstrict : HasStrictDerivAt sTilde a 0 := by
    have hcd : ContDiffAt ℂ 1 sTilde 0 := hana.contDiffAt.of_le le_top
    have hf := hcd.hasStrictFDerivAt_fderiv one_ne_zero
    have hderiv_eq : fderiv ℂ sTilde 0 = ContinuousLinearMap.toSpanSingleton ℂ a := by
      ext
      simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
      rfl
    rwa [hderiv_eq] at hf
  have hbound_ev : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0),
      ‖sTilde p.1 - sTilde p.2 - a * (p.1 - p.2)‖ ≤ (‖a‖ / 2) * ‖p.1 - p.2‖ := by
    filter_upwards [hstrict.isLittleO.bound (half_pos ha_pos)] with p hp
    simpa [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm] using hp
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hbound_ev
  rcases hbound_ev with ⟨p₁, hp₁, p₂, hp₂, hpair⟩
  rcases Metric.mem_nhds_iff.mp hp₁ with ⟨r₁, hr₁, hr₁_sub⟩
  rcases Metric.mem_nhds_iff.mp hp₂ with ⟨r₂, hr₂, hr₂_sub⟩
  set ρ := min (min r₁ r₂) r₀
  have hρ_pos : 0 < ρ := lt_min (lt_min hr₁ hr₂) hr₀
  have hρ_le_r₀ : ρ ≤ r₀ := min_le_right _ _
  have hbi : ∀ s s' : ℂ, s ∈ openDisk ρ → s' ∈ openDisk ρ →
      (‖a‖ / 2) * ‖s - s'‖ ≤ ‖sTilde s - sTilde s'‖ ∧
      ‖sTilde s - sTilde s'‖ ≤ (3 / 2 * ‖a‖) * ‖s - s'‖ := by
    intro s s' hs hs'
    have hs1 : p₁ s := hr₁_sub (openDisk_mono (le_trans (min_le_left _ _) (min_le_left _ _)) hs)
    have hs2 : p₂ s' := hr₂_sub (openDisk_mono (le_trans (min_le_left _ _) (min_le_right _ _)) hs')
    have herr := hpair hs1 hs2
    have hnorm_mul : ‖a * (s - s')‖ = ‖a‖ * ‖s - s'‖ := norm_mul a (s - s')
    constructor
    · have htri : ‖a * (s - s')‖ - ‖sTilde s - sTilde s'‖ ≤
          ‖sTilde s - sTilde s' - a * (s - s')‖ := by
        have := norm_sub_norm_le (a * (s - s')) (sTilde s - sTilde s')
        rwa [norm_sub_rev (a * (s - s'))] at this
      linarith
    · have htri : ‖sTilde s - sTilde s'‖ ≤
          ‖sTilde s - sTilde s' - a * (s - s')‖ + ‖a * (s - s')‖ := by
        have := norm_add_le (sTilde s - sTilde s' - a * (s - s')) (a * (s - s'))
        simpa [sub_add_cancel] using this
      linarith
  let e : ℂ ≃L[ℂ] ℂ :=
    { toLinearEquiv := LinearEquiv.smulOfNeZero ℂ ℂ a hderiv
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have he_eq : (e : ℂ →L[ℂ] ℂ) = ContinuousLinearMap.toSpanSingleton ℂ a := by
    ext
    change a * (1 : ℂ) = (1 : ℂ) • a
    simp
  have hstrict_e : HasStrictFDerivAt sTilde (e : ℂ →L[ℂ] ℂ) 0 := by rwa [he_eq]
  set sInv : ℂ → ℂ := hstrict_e.localInverse sTilde e 0
  have hsInv_zero : sInv 0 = 0 := by
    have := hstrict_e.localInverse_apply_image
    rwa [h0] at this
  have hsInv_right : ∀ᶠ w in 𝓝 (0 : ℂ), sTilde (sInv w) = w := by
    have := hstrict_e.eventually_right_inverse
    rwa [h0] at this
  have hsInv_cont : ContinuousAt sInv 0 := by
    have := (hstrict_e.to_localInverse).continuousAt
    rwa [h0] at this
  have hsInv_mem : ∀ᶠ w in 𝓝 (0 : ℂ), sInv w ∈ openDisk ρ := by
    have hopen : openDisk ρ ∈ 𝓝 (sInv 0) := by
      rw [hsInv_zero]
      exact Metric.isOpen_ball.mem_nhds (zero_mem_openDisk hρ_pos)
    exact hsInv_cont.eventually hopen
  rcases Metric.mem_nhds_iff.mp (hsInv_mem.and hsInv_right) with ⟨ρ', hρ'_pos, hρ'_sub⟩
  exact ⟨ρ, ρ', sInv, hρ_pos, hρ_le_r₀, hρ'_pos, hbi, fun w hw => hρ'_sub hw, hsInv_zero⟩

lemma isLogHolderNearZero_comp_holo {f : ℂ → ℝ} {sTilde : ℂ → ℂ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hsTilde : DifferentiableOn ℂ sTilde (openDisk r₀))
    (h0 : sTilde 0 = 0) (hderiv : deriv sTilde 0 ≠ 0) :
    IsLogHolderNearZero f ↔ IsLogHolderNearZero (f ∘ sTilde) := by
  rcases holomorphic_coord_biLipschitz hr₀ hsTilde h0 hderiv with
    ⟨ρ, ρ', sInv, hρ_pos, _, hρ'_pos, hbi, hsInv_prop, hsInv_zero⟩
  set K₁ : ℝ := 3 / 2 * ‖deriv sTilde 0‖
  set K₂ : ℝ := 2 / ‖deriv sTilde 0‖
  have ha_pos : 0 < ‖deriv sTilde 0‖ := norm_pos_iff.mpr hderiv
  have hK₁_pos : 0 < K₁ := by positivity
  have hK₂_pos : 0 < K₂ := by positivity
  constructor
  · rintro ⟨δ, hδ, hδ1, C, hC, hbound⟩
    rcases logHolderModulus_mul_le hK₁_pos with ⟨δm, hδm_pos, hδm1, hmul_le⟩
    set δ' := min (min ρ (δ / K₁)) (min (δm / 2) (Real.exp (-2) / (2 * K₁)))
    have hδ'_pos : 0 < δ' :=
      lt_min (lt_min hρ_pos (div_pos hδ hK₁_pos))
        (lt_min (half_pos hδm_pos) (div_pos exp_neg_two_pos (by positivity)))
    have hδ'_lt1 : δ' < 1 := by
      have : δ' ≤ δm / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    refine ⟨δ', hδ'_pos, hδ'_lt1, 2 * C, by linarith, fun s s' hs hs' => ?_⟩
    have hsρ : s ∈ openDisk ρ := openDisk_mono (le_trans (min_le_left _ _) (min_le_left _ _)) hs
    have hs'ρ : s' ∈ openDisk ρ := openDisk_mono (le_trans (min_le_left _ _) (min_le_left _ _)) hs'
    have h0ρ : (0 : ℂ) ∈ openDisk ρ := zero_mem_openDisk hρ_pos
    have hs_img : sTilde s ∈ openDisk δ := by
      rw [mem_openDisk]
      have h1 := (hbi s 0 hsρ h0ρ).2
      rw [h0, sub_zero, sub_zero] at h1
      have h2 : ‖s‖ < δ / K₁ :=
        lt_of_lt_of_le (mem_openDisk.mp hs) (le_trans (min_le_left _ _) (min_le_right _ _))
      have h3 : K₁ * ‖s‖ < δ := (lt_div_iff₀' hK₁_pos).mp h2
      linarith
    have hs'_img : sTilde s' ∈ openDisk δ := by
      rw [mem_openDisk]
      have h1 := (hbi s' 0 hs'ρ h0ρ).2
      rw [h0, sub_zero, sub_zero] at h1
      have h2 : ‖s'‖ < δ / K₁ :=
        lt_of_lt_of_le (mem_openDisk.mp hs') (le_trans (min_le_left _ _) (min_le_right _ _))
      have h3 : K₁ * ‖s'‖ < δ := (lt_div_iff₀' hK₁_pos).mp h2
      linarith
    have hdiff_le : ‖sTilde s - sTilde s'‖ ≤ K₁ * ‖s - s'‖ := (hbi s s' hsρ hs'ρ).2
    have hdiff_lt_δm : ‖s - s'‖ < δm := by
      have h1 : ‖s‖ < δm / 2 :=
        lt_of_lt_of_le (mem_openDisk.mp hs) (le_trans (min_le_right _ _) (min_le_left _ _))
      have h2 : ‖s'‖ < δm / 2 :=
        lt_of_lt_of_le (mem_openDisk.mp hs') (le_trans (min_le_right _ _) (min_le_left _ _))
      linarith [norm_sub_le s s']
    have hKdiff_lt : K₁ * ‖s - s'‖ < Real.exp (-2) := by
      have h1 : ‖s‖ < Real.exp (-2) / (2 * K₁) :=
        lt_of_lt_of_le (mem_openDisk.mp hs) (le_trans (min_le_right _ _) (min_le_right _ _))
      have h2 : ‖s'‖ < Real.exp (-2) / (2 * K₁) :=
        lt_of_lt_of_le (mem_openDisk.mp hs') (le_trans (min_le_right _ _) (min_le_right _ _))
      have h3 : ‖s - s'‖ < Real.exp (-2) / K₁ := by
        have := norm_sub_le s s'
        have hadd : Real.exp (-2) / (2 * K₁) + Real.exp (-2) / (2 * K₁) = Real.exp (-2) / K₁ := by
          ring
        linarith
      exact (lt_div_iff₀' hK₁_pos).mp h3
    have hmono : logHolderModulus ‖sTilde s - sTilde s'‖ ≤ logHolderModulus (K₁ * ‖s - s'‖) :=
      logHolderModulus_monoOn ⟨norm_nonneg _, lt_of_le_of_lt hdiff_le hKdiff_lt⟩
        ⟨mul_nonneg (le_of_lt hK₁_pos) (norm_nonneg _), hKdiff_lt⟩ hdiff_le
    have hscale : logHolderModulus (K₁ * ‖s - s'‖) ≤ 2 * logHolderModulus ‖s - s'‖ :=
      hmul_le ‖s - s'‖ (norm_nonneg _) hdiff_lt_δm
    calc |(f ∘ sTilde) s - (f ∘ sTilde) s'| = |f (sTilde s) - f (sTilde s')| := rfl
      _ ≤ C * logHolderModulus ‖sTilde s - sTilde s'‖ := hbound (sTilde s) (sTilde s') hs_img hs'_img
      _ ≤ C * (2 * logHolderModulus ‖s - s'‖) :=
          mul_le_mul_of_nonneg_left (le_trans hmono hscale) hC
      _ = 2 * C * logHolderModulus ‖s - s'‖ := by ring
  · rintro ⟨δ, hδ, hδ1, C, hC, hbound⟩
    rcases logHolderModulus_mul_le hK₂_pos with ⟨δm, hδm_pos, hδm1, hmul_le⟩
    set δ' := min (min ρ' (δ / K₂)) (min (δm / 2) (Real.exp (-2) / (2 * K₂)))
    have hδ'_pos : 0 < δ' :=
      lt_min (lt_min hρ'_pos (div_pos hδ hK₂_pos))
        (lt_min (half_pos hδm_pos) (div_pos exp_neg_two_pos (by positivity)))
    have hδ'_lt1 : δ' < 1 := by
      have : δ' ≤ δm / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    refine ⟨δ', hδ'_pos, hδ'_lt1, 2 * C, by linarith, fun w w' hw hw' => ?_⟩
    have hwρ' : w ∈ openDisk ρ' := openDisk_mono (le_trans (min_le_left _ _) (min_le_left _ _)) hw
    have hw'ρ' : w' ∈ openDisk ρ' := openDisk_mono (le_trans (min_le_left _ _) (min_le_left _ _)) hw'
    rcases hsInv_prop w hwρ' with ⟨hsw_ρ, hsw_eq⟩
    rcases hsInv_prop w' hw'ρ' with ⟨hsw'_ρ, hsw'_eq⟩
    have h0ρ : (0 : ℂ) ∈ openDisk ρ := zero_mem_openDisk hρ_pos
    have hinv_diff : ‖sInv w - sInv w'‖ ≤ K₂ * ‖w - w'‖ := by
      have hlow := (hbi (sInv w) (sInv w') hsw_ρ hsw'_ρ).1
      rw [hsw_eq, hsw'_eq] at hlow
      have : ‖sInv w - sInv w'‖ ≤ (‖deriv sTilde 0‖ / 2)⁻¹ * ‖w - w'‖ := by
        rw [inv_mul_eq_div, le_div_iff₀' (half_pos ha_pos)]
        exact hlow
      simpa [K₂, div_eq_mul_inv] using this
    have hsw_δ : sInv w ∈ openDisk δ := by
      rw [mem_openDisk]
      have hlow := (hbi (sInv w) 0 hsw_ρ h0ρ).1
      rw [hsw_eq, h0, sub_zero, sub_zero] at hlow
      have hw_lt : ‖w‖ < δ / K₂ :=
        lt_of_lt_of_le (mem_openDisk.mp hw) (le_trans (min_le_left _ _) (min_le_right _ _))
      have h1 : ‖sInv w‖ ≤ K₂ * ‖w‖ := by
        have : ‖sInv w‖ ≤ (‖deriv sTilde 0‖ / 2)⁻¹ * ‖w‖ := by
          rw [inv_mul_eq_div, le_div_iff₀' (half_pos ha_pos)]
          exact hlow
        simpa [K₂, div_eq_mul_inv] using this
      have h2 : K₂ * ‖w‖ < δ := (lt_div_iff₀' hK₂_pos).mp hw_lt
      linarith
    have hsw'_δ : sInv w' ∈ openDisk δ := by
      rw [mem_openDisk]
      have hlow := (hbi (sInv w') 0 hsw'_ρ h0ρ).1
      rw [hsw'_eq, h0, sub_zero, sub_zero] at hlow
      have hw'_lt : ‖w'‖ < δ / K₂ :=
        lt_of_lt_of_le (mem_openDisk.mp hw') (le_trans (min_le_left _ _) (min_le_right _ _))
      have h1 : ‖sInv w'‖ ≤ K₂ * ‖w'‖ := by
        have : ‖sInv w'‖ ≤ (‖deriv sTilde 0‖ / 2)⁻¹ * ‖w'‖ := by
          rw [inv_mul_eq_div, le_div_iff₀' (half_pos ha_pos)]
          exact hlow
        simpa [K₂, div_eq_mul_inv] using this
      have h2 : K₂ * ‖w'‖ < δ := (lt_div_iff₀' hK₂_pos).mp hw'_lt
      linarith
    have hdiff_lt_δm : ‖w - w'‖ < δm := by
      have h1 : ‖w‖ < δm / 2 :=
        lt_of_lt_of_le (mem_openDisk.mp hw) (le_trans (min_le_right _ _) (min_le_left _ _))
      have h2 : ‖w'‖ < δm / 2 :=
        lt_of_lt_of_le (mem_openDisk.mp hw') (le_trans (min_le_right _ _) (min_le_left _ _))
      linarith [norm_sub_le w w']
    have hKdiff_lt : K₂ * ‖w - w'‖ < Real.exp (-2) := by
      have h1 : ‖w‖ < Real.exp (-2) / (2 * K₂) :=
        lt_of_lt_of_le (mem_openDisk.mp hw) (le_trans (min_le_right _ _) (min_le_right _ _))
      have h2 : ‖w'‖ < Real.exp (-2) / (2 * K₂) :=
        lt_of_lt_of_le (mem_openDisk.mp hw') (le_trans (min_le_right _ _) (min_le_right _ _))
      have h3 : ‖w - w'‖ < Real.exp (-2) / K₂ := by
        have := norm_sub_le w w'
        have hadd : Real.exp (-2) / (2 * K₂) + Real.exp (-2) / (2 * K₂) = Real.exp (-2) / K₂ := by
          ring
        linarith
      exact (lt_div_iff₀' hK₂_pos).mp h3
    have hmono : logHolderModulus ‖sInv w - sInv w'‖ ≤ logHolderModulus (K₂ * ‖w - w'‖) :=
      logHolderModulus_monoOn ⟨norm_nonneg _, lt_of_le_of_lt hinv_diff hKdiff_lt⟩
        ⟨mul_nonneg (le_of_lt hK₂_pos) (norm_nonneg _), hKdiff_lt⟩ hinv_diff
    have hscale : logHolderModulus (K₂ * ‖w - w'‖) ≤ 2 * logHolderModulus ‖w - w'‖ :=
      hmul_le ‖w - w'‖ (norm_nonneg _) hdiff_lt_δm
    calc |f w - f w'| = |(f ∘ sTilde) (sInv w) - (f ∘ sTilde) (sInv w')| := by
          simp only [Function.comp_apply, hsw_eq, hsw'_eq]
      _ ≤ C * logHolderModulus ‖sInv w - sInv w'‖ := hbound (sInv w) (sInv w') hsw_δ hsw'_δ
      _ ≤ C * (2 * logHolderModulus ‖w - w'‖) :=
          mul_le_mul_of_nonneg_left (le_trans hmono hscale) hC
      _ = 2 * C * logHolderModulus ‖w - w'‖ := by ring

lemma isHolderAtZero_comp_holo {f : ℂ → ℝ} {sTilde : ℂ → ℂ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hsTilde : DifferentiableOn ℂ sTilde (openDisk r₀))
    (h0 : sTilde 0 = 0) (hderiv : deriv sTilde 0 ≠ 0) :
    IsHolderAtZero f ↔ IsHolderAtZero (f ∘ sTilde) := by
  rcases holomorphic_coord_biLipschitz hr₀ hsTilde h0 hderiv with
    ⟨ρ, ρ', sInv, hρ_pos, _, hρ'_pos, hbi, hsInv_prop, hsInv_zero⟩
  set K₁ : ℝ := 3 / 2 * ‖deriv sTilde 0‖
  set K₂ : ℝ := 2 / ‖deriv sTilde 0‖
  have ha_pos : 0 < ‖deriv sTilde 0‖ := norm_pos_iff.mpr hderiv
  have hK₁_pos : 0 < K₁ := by positivity
  have hK₂_pos : 0 < K₂ := by positivity
  constructor
  · rintro ⟨δ, hδ, C, γ, hC, hγ, hbound⟩
    set δ' := min ρ (δ / K₁)
    have hδ'_pos : 0 < δ' := lt_min hρ_pos (div_pos hδ hK₁_pos)
    refine ⟨δ', hδ'_pos, C * K₁ ^ γ, γ, mul_nonneg hC (Real.rpow_nonneg (le_of_lt hK₁_pos) γ), hγ,
      fun s hs => ?_⟩
    have hsρ : s ∈ openDisk ρ := openDisk_mono (min_le_left _ _) hs
    have h0ρ : (0 : ℂ) ∈ openDisk ρ := zero_mem_openDisk hρ_pos
    have hnorm_le : ‖sTilde s‖ ≤ K₁ * ‖s‖ := by
      have h1 := (hbi s 0 hsρ h0ρ).2
      simpa [h0] using h1
    have hs_img : sTilde s ∈ openDisk δ := by
      rw [mem_openDisk]
      have h2 : ‖s‖ < δ / K₁ := lt_of_lt_of_le (mem_openDisk.mp hs) (min_le_right _ _)
      have h3 : K₁ * ‖s‖ < δ := (lt_div_iff₀' hK₁_pos).mp h2
      linarith
    have hrpow : ‖sTilde s‖ ^ γ ≤ K₁ ^ γ * ‖s‖ ^ γ := by
      calc ‖sTilde s‖ ^ γ ≤ (K₁ * ‖s‖) ^ γ :=
            Real.rpow_le_rpow (norm_nonneg _) hnorm_le (le_of_lt hγ)
        _ = K₁ ^ γ * ‖s‖ ^ γ := Real.mul_rpow (le_of_lt hK₁_pos) (norm_nonneg _)
    calc |(f ∘ sTilde) s - (f ∘ sTilde) 0| = |f (sTilde s) - f 0| := by simp [h0]
      _ ≤ C * ‖sTilde s‖ ^ γ := hbound (sTilde s) hs_img
      _ ≤ C * (K₁ ^ γ * ‖s‖ ^ γ) := mul_le_mul_of_nonneg_left hrpow hC
      _ = C * K₁ ^ γ * ‖s‖ ^ γ := by ring
  · rintro ⟨δ, hδ, C, γ, hC, hγ, hbound⟩
    set δ' := min ρ' (δ / K₂)
    have hδ'_pos : 0 < δ' := lt_min hρ'_pos (div_pos hδ hK₂_pos)
    refine ⟨δ', hδ'_pos, C * K₂ ^ γ, γ, mul_nonneg hC (Real.rpow_nonneg (le_of_lt hK₂_pos) γ), hγ,
      fun w hw => ?_⟩
    have hwρ' : w ∈ openDisk ρ' := openDisk_mono (min_le_left _ _) hw
    rcases hsInv_prop w hwρ' with ⟨hsw_ρ, hsw_eq⟩
    have h0ρ : (0 : ℂ) ∈ openDisk ρ := zero_mem_openDisk hρ_pos
    have hnorm_le : ‖sInv w‖ ≤ K₂ * ‖w‖ := by
      have hlow := (hbi (sInv w) 0 hsw_ρ h0ρ).1
      rw [hsw_eq, h0, sub_zero, sub_zero] at hlow
      have : ‖sInv w‖ ≤ (‖deriv sTilde 0‖ / 2)⁻¹ * ‖w‖ := by
        rw [inv_mul_eq_div, le_div_iff₀' (half_pos ha_pos)]
        exact hlow
      simpa [K₂, div_eq_mul_inv] using this
    have hsw_δ : sInv w ∈ openDisk δ := by
      rw [mem_openDisk]
      have h2 : ‖w‖ < δ / K₂ := lt_of_lt_of_le (mem_openDisk.mp hw) (min_le_right _ _)
      have h3 : K₂ * ‖w‖ < δ := (lt_div_iff₀' hK₂_pos).mp h2
      linarith
    have hrpow : ‖sInv w‖ ^ γ ≤ K₂ ^ γ * ‖w‖ ^ γ := by
      calc ‖sInv w‖ ^ γ ≤ (K₂ * ‖w‖) ^ γ :=
            Real.rpow_le_rpow (norm_nonneg _) hnorm_le (le_of_lt hγ)
        _ = K₂ ^ γ * ‖w‖ ^ γ := Real.mul_rpow (le_of_lt hK₂_pos) (norm_nonneg _)
    calc |f w - f 0| = |(f ∘ sTilde) (sInv w) - (f ∘ sTilde) 0| := by simp [hsw_eq, h0]
      _ ≤ C * ‖sInv w‖ ^ γ := hbound (sInv w) hsw_δ
      _ ≤ C * (K₂ ^ γ * ‖w‖ ^ γ) := mul_le_mul_of_nonneg_left hrpow hC
      _ = C * K₂ ^ γ * ‖w‖ ^ γ := by ring

lemma isHolderNearZero_comp_holo {f : ℂ → ℝ} {sTilde : ℂ → ℂ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hsTilde : DifferentiableOn ℂ sTilde (openDisk r₀))
    (h0 : sTilde 0 = 0) (hderiv : deriv sTilde 0 ≠ 0) :
    IsHolderNearZero f ↔ IsHolderNearZero (f ∘ sTilde) := by
  rcases holomorphic_coord_biLipschitz hr₀ hsTilde h0 hderiv with
    ⟨ρ, ρ', sInv, hρ_pos, _, hρ'_pos, hbi, hsInv_prop, _⟩
  set K₁ : ℝ := 3 / 2 * ‖deriv sTilde 0‖
  set K₂ : ℝ := 2 / ‖deriv sTilde 0‖
  have ha_pos : 0 < ‖deriv sTilde 0‖ := norm_pos_iff.mpr hderiv
  have hK₁_pos : 0 < K₁ := by positivity
  have hK₂_pos : 0 < K₂ := by positivity
  constructor
  · rintro ⟨δ, hδ, C, γ, hC, hγ, hbound⟩
    set δ' := min ρ (δ / K₁)
    have hδ'_pos : 0 < δ' := lt_min hρ_pos (div_pos hδ hK₁_pos)
    refine ⟨δ', hδ'_pos, C * K₁ ^ γ, γ, mul_nonneg hC (Real.rpow_nonneg (le_of_lt hK₁_pos) γ), hγ,
      fun s s' hs hs' => ?_⟩
    have hsρ : s ∈ openDisk ρ := openDisk_mono (min_le_left _ _) hs
    have hs'ρ : s' ∈ openDisk ρ := openDisk_mono (min_le_left _ _) hs'
    have h0ρ : (0 : ℂ) ∈ openDisk ρ := zero_mem_openDisk hρ_pos
    have hs_img : sTilde s ∈ openDisk δ := by
      rw [mem_openDisk]
      have h1 : ‖sTilde s‖ ≤ K₁ * ‖s‖ := by simpa [h0] using (hbi s 0 hsρ h0ρ).2
      have h2 : K₁ * ‖s‖ < δ := (lt_div_iff₀' hK₁_pos).mp
        (lt_of_lt_of_le (mem_openDisk.mp hs) (min_le_right _ _))
      linarith
    have hs'_img : sTilde s' ∈ openDisk δ := by
      rw [mem_openDisk]
      have h1 : ‖sTilde s'‖ ≤ K₁ * ‖s'‖ := by simpa [h0] using (hbi s' 0 hs'ρ h0ρ).2
      have h2 : K₁ * ‖s'‖ < δ := (lt_div_iff₀' hK₁_pos).mp
        (lt_of_lt_of_le (mem_openDisk.mp hs') (min_le_right _ _))
      linarith
    have hrpow : ‖sTilde s - sTilde s'‖ ^ γ ≤ K₁ ^ γ * ‖s - s'‖ ^ γ := by
      calc ‖sTilde s - sTilde s'‖ ^ γ ≤ (K₁ * ‖s - s'‖) ^ γ :=
            Real.rpow_le_rpow (norm_nonneg _) (hbi s s' hsρ hs'ρ).2 (le_of_lt hγ)
        _ = K₁ ^ γ * ‖s - s'‖ ^ γ := Real.mul_rpow (le_of_lt hK₁_pos) (norm_nonneg _)
    calc |(f ∘ sTilde) s - (f ∘ sTilde) s'| = |f (sTilde s) - f (sTilde s')| := rfl
      _ ≤ C * ‖sTilde s - sTilde s'‖ ^ γ := hbound (sTilde s) (sTilde s') hs_img hs'_img
      _ ≤ C * (K₁ ^ γ * ‖s - s'‖ ^ γ) := mul_le_mul_of_nonneg_left hrpow hC
      _ = C * K₁ ^ γ * ‖s - s'‖ ^ γ := by ring
  · rintro ⟨δ, hδ, C, γ, hC, hγ, hbound⟩
    set δ' := min ρ' (δ / K₂)
    have hδ'_pos : 0 < δ' := lt_min hρ'_pos (div_pos hδ hK₂_pos)
    refine ⟨δ', hδ'_pos, C * K₂ ^ γ, γ, mul_nonneg hC (Real.rpow_nonneg (le_of_lt hK₂_pos) γ), hγ,
      fun w w' hw hw' => ?_⟩
    have hwρ' : w ∈ openDisk ρ' := openDisk_mono (min_le_left _ _) hw
    have hw'ρ' : w' ∈ openDisk ρ' := openDisk_mono (min_le_left _ _) hw'
    rcases hsInv_prop w hwρ' with ⟨hsw_ρ, hsw_eq⟩
    rcases hsInv_prop w' hw'ρ' with ⟨hsw'_ρ, hsw'_eq⟩
    have h0ρ : (0 : ℂ) ∈ openDisk ρ := zero_mem_openDisk hρ_pos
    have hinv_diff : ‖sInv w - sInv w'‖ ≤ K₂ * ‖w - w'‖ := by
      have hlow := (hbi (sInv w) (sInv w') hsw_ρ hsw'_ρ).1
      rw [hsw_eq, hsw'_eq] at hlow
      have : ‖sInv w - sInv w'‖ ≤ (‖deriv sTilde 0‖ / 2)⁻¹ * ‖w - w'‖ := by
        rw [inv_mul_eq_div, le_div_iff₀' (half_pos ha_pos)]
        exact hlow
      simpa [K₂, div_eq_mul_inv] using this
    have hsw_δ : sInv w ∈ openDisk δ := by
      rw [mem_openDisk]
      have hlow := (hbi (sInv w) 0 hsw_ρ h0ρ).1
      rw [hsw_eq, h0, sub_zero, sub_zero] at hlow
      have h1 : ‖sInv w‖ ≤ K₂ * ‖w‖ := by
        have : ‖sInv w‖ ≤ (‖deriv sTilde 0‖ / 2)⁻¹ * ‖w‖ := by
          rw [inv_mul_eq_div, le_div_iff₀' (half_pos ha_pos)]
          exact hlow
        simpa [K₂, div_eq_mul_inv] using this
      have h2 : K₂ * ‖w‖ < δ := (lt_div_iff₀' hK₂_pos).mp
        (lt_of_lt_of_le (mem_openDisk.mp hw) (min_le_right _ _))
      linarith
    have hsw'_δ : sInv w' ∈ openDisk δ := by
      rw [mem_openDisk]
      have hlow := (hbi (sInv w') 0 hsw'_ρ h0ρ).1
      rw [hsw'_eq, h0, sub_zero, sub_zero] at hlow
      have h1 : ‖sInv w'‖ ≤ K₂ * ‖w'‖ := by
        have : ‖sInv w'‖ ≤ (‖deriv sTilde 0‖ / 2)⁻¹ * ‖w'‖ := by
          rw [inv_mul_eq_div, le_div_iff₀' (half_pos ha_pos)]
          exact hlow
        simpa [K₂, div_eq_mul_inv] using this
      have h2 : K₂ * ‖w'‖ < δ := (lt_div_iff₀' hK₂_pos).mp
        (lt_of_lt_of_le (mem_openDisk.mp hw') (min_le_right _ _))
      linarith
    have hrpow : ‖sInv w - sInv w'‖ ^ γ ≤ K₂ ^ γ * ‖w - w'‖ ^ γ := by
      calc ‖sInv w - sInv w'‖ ^ γ ≤ (K₂ * ‖w - w'‖) ^ γ :=
            Real.rpow_le_rpow (norm_nonneg _) hinv_diff (le_of_lt hγ)
        _ = K₂ ^ γ * ‖w - w'‖ ^ γ := Real.mul_rpow (le_of_lt hK₂_pos) (norm_nonneg _)
    calc |f w - f w'| = |(f ∘ sTilde) (sInv w) - (f ∘ sTilde) (sInv w')| := by
          simp only [Function.comp_apply, hsw_eq, hsw'_eq]
      _ ≤ C * ‖sInv w - sInv w'‖ ^ γ := hbound (sInv w) (sInv w') hsw_δ hsw'_δ
      _ ≤ C * (K₂ ^ γ * ‖w - w'‖ ^ γ) := mul_le_mul_of_nonneg_left hrpow hC
      _ = C * K₂ ^ γ * ‖w - w'‖ ^ γ := by ring

/-! ### 3. Smooth-Quotient Lipschitz Lemma -/

/-- For any function `δ : ℂ → ℝ` vanishing at `0` and Lipschitz on `openDisk r₀`, the quotient
`s ↦ if s = 0 then 0 else δ s / Real.log (‖s‖⁻¹)` is Lipschitz (hence `IsHolderNearZero` and
`IsLogHolderNearZero`) near `0`. -/
lemma lipschitz_div_log_of_lipschitz_zero {δ : ℂ → ℝ} {r₀ L : ℝ} (hr₀ : 0 < r₀) (hL : 0 ≤ L)
    (hδ0 : δ 0 = 0)
    (hlip : ∀ s s' : ℂ, s ∈ openDisk r₀ → s' ∈ openDisk r₀ → |δ s - δ s'| ≤ L * ‖s - s'‖) :
    ∃ r₁ : ℝ, 0 < r₁ ∧
      ∀ s s' : ℂ, s ∈ openDisk r₁ → s' ∈ openDisk r₁ →
        |(if s = 0 then 0 else δ s / Real.log ‖s‖⁻¹) -
          (if s' = 0 then 0 else δ s' / Real.log ‖s'‖⁻¹)| ≤ L * ‖s - s'‖ := by
  set r₁ := min r₀ (Real.exp (-2))
  have hr₁ : 0 < r₁ := lt_min hr₀ exp_neg_two_pos
  have hlog_ge2 : ∀ z : ℂ, z ∈ openDisk r₁ → z ≠ 0 → 2 < Real.log ‖z‖⁻¹ := by
    intro z hz hz0
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hnorm_lt : ‖z‖ < Real.exp (-2) := lt_of_lt_of_le (mem_openDisk.mp hz) (min_le_right _ _)
    have hlog_lt : Real.log ‖z‖ < -2 := by
      have := Real.log_lt_log hnorm_pos hnorm_lt
      rwa [Real.log_exp] at this
    rw [Real.log_inv]
    linarith
  have hstep : ∀ a b : ℂ, a ∈ openDisk r₁ → b ∈ openDisk r₁ → ‖b‖ ≤ ‖a‖ →
      |(if a = 0 then 0 else δ a / Real.log ‖a‖⁻¹) -
        (if b = 0 then 0 else δ b / Real.log ‖b‖⁻¹)| ≤ L * ‖a - b‖ := by
    intro a b ha hb hba
    have ha0 : a ∈ openDisk r₀ := openDisk_mono (min_le_left _ _) ha
    have hb0 : b ∈ openDisk r₀ := openDisk_mono (min_le_left _ _) hb
    by_cases hbz : b = 0
    · subst hbz
      by_cases haz : a = 0
      · simp [haz]
      · simp only [haz, ↓reduceIte, sub_zero]
        have hlog2 := hlog_ge2 a ha haz
        have hδa : |δ a| ≤ L * ‖a‖ := by
          simpa [hδ0] using hlip a 0 ha0 (zero_mem_openDisk hr₀)
        rw [abs_div, abs_of_pos (by linarith : 0 < Real.log ‖a‖⁻¹)]
        calc |δ a| / Real.log ‖a‖⁻¹ ≤ |δ a| / 2 :=
              div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (le_of_lt hlog2)
          _ ≤ (L * ‖a‖) / 2 := div_le_div_of_nonneg_right hδa (by norm_num)
          _ ≤ L * ‖a‖ := by nlinarith [norm_nonneg a]
    · have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hbz
      have ha_pos : 0 < ‖a‖ := lt_of_lt_of_le hb_pos hba
      have haz : a ≠ 0 := norm_pos_iff.mp ha_pos
      simp only [haz, hbz, ↓reduceIte]
      have ha_lt : ‖a‖ < Real.exp (-2) := lt_of_lt_of_le (mem_openDisk.mp ha) (min_le_right _ _)
      have hb_lt : ‖b‖ < Real.exp (-2) := lt_of_lt_of_le (mem_openDisk.mp hb) (min_le_right _ _)
      have hloga := hlog_ge2 a ha haz
      have hlogb := hlog_ge2 b hb hbz
      have hsplit : δ a / Real.log ‖a‖⁻¹ - δ b / Real.log ‖b‖⁻¹ =
          (δ a - δ b) / Real.log ‖a‖⁻¹ +
            δ b * (logHolderModulus ‖a‖ - logHolderModulus ‖b‖) := by
        rw [logHolderModulus_of_mem ha_pos (lt_trans ha_lt exp_neg_two_lt_one),
            logHolderModulus_of_mem hb_pos (lt_trans hb_lt exp_neg_two_lt_one)]
        ring
      rw [hsplit]
      have hterm1 : |(δ a - δ b) / Real.log ‖a‖⁻¹| ≤ (L / 2) * ‖a - b‖ := by
        rw [abs_div, abs_of_pos (by linarith : 0 < Real.log ‖a‖⁻¹)]
        calc |δ a - δ b| / Real.log ‖a‖⁻¹ ≤ |δ a - δ b| / 2 :=
              div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (le_of_lt hloga)
          _ ≤ (L * ‖a - b‖) / 2 := div_le_div_of_nonneg_right (hlip a b ha0 hb0) (by norm_num)
          _ = (L / 2) * ‖a - b‖ := by ring
      have hg_diff : 0 ≤ logHolderModulus ‖a‖ - logHolderModulus ‖b‖ ∧
          logHolderModulus ‖a‖ - logHolderModulus ‖b‖ ≤
            (1 / (‖b‖ * (Real.log ‖b‖) ^ 2)) * (‖a‖ - ‖b‖) := by
        constructor
        · exact sub_nonneg.mpr (logHolderModulus_monoOn ⟨le_of_lt hb_pos, hb_lt⟩
            ⟨le_of_lt ha_pos, ha_lt⟩ hba)
        · rcases eq_or_lt_of_le hba with heq | hlt
          · simp [heq]
          · have hcont : ContinuousOn logHolderModulus (Set.Icc ‖b‖ ‖a‖) := fun x hx =>
              (hasDerivAt_logHolderModulus (lt_of_lt_of_le hb_pos hx.1)
                (lt_of_le_of_lt hx.2 (lt_trans ha_lt exp_neg_two_lt_one))).continuousAt.continuousWithinAt
            have hdiff : DifferentiableOn ℝ logHolderModulus (Set.Ioo ‖b‖ ‖a‖) := fun x hx =>
              (hasDerivAt_logHolderModulus (lt_trans hb_pos hx.1)
                (lt_trans hx.2 (lt_trans ha_lt exp_neg_two_lt_one))).differentiableAt.differentiableWithinAt
            rcases exists_deriv_eq_slope logHolderModulus hlt hcont hdiff with ⟨c, hc, hslope⟩
            have hc_mem : c ∈ Set.Ioo (0 : ℝ) (Real.exp (-2)) :=
              ⟨lt_trans hb_pos hc.1, lt_trans hc.2 ha_lt⟩
            have hb_mem : ‖b‖ ∈ Set.Ioo (0 : ℝ) (Real.exp (-2)) := ⟨hb_pos, hb_lt⟩
            have hanti : deriv logHolderModulus c ≤ deriv logHolderModulus ‖b‖ :=
              antitoneOn_deriv_logHolderModulus hb_mem hc_mem (le_of_lt hc.1)
            rw [deriv_logHolderModulus hb_pos (lt_trans hb_lt exp_neg_two_lt_one)] at hanti
            have hsub_pos : 0 < ‖a‖ - ‖b‖ := sub_pos.mpr hlt
            rw [hslope, div_le_iff₀ hsub_pos] at hanti
            exact hanti
      have hterm2 : |δ b * (logHolderModulus ‖a‖ - logHolderModulus ‖b‖)| ≤ (L / 4) * ‖a - b‖ := by
        rw [abs_mul, abs_of_nonneg hg_diff.1]
        have hδb : |δ b| ≤ L * ‖b‖ := by
          simpa [hδ0] using hlip b 0 hb0 (zero_mem_openDisk hr₀)
        have hlogb_sq : 4 ≤ (Real.log ‖b‖) ^ 2 := by
          have : Real.log ‖b‖ < -2 := by rw [Real.log_inv] at hlogb; linarith
          nlinarith
        have h1 : |δ b| * (logHolderModulus ‖a‖ - logHolderModulus ‖b‖) ≤
            (L * ‖b‖) * ((1 / (‖b‖ * (Real.log ‖b‖) ^ 2)) * (‖a‖ - ‖b‖)) :=
          mul_le_mul hδb hg_diff.2 hg_diff.1 (mul_nonneg hL (le_of_lt hb_pos))
        have hcancel : (L * ‖b‖) * ((1 / (‖b‖ * (Real.log ‖b‖) ^ 2)) * (‖a‖ - ‖b‖)) =
            (L / (Real.log ‖b‖) ^ 2) * (‖a‖ - ‖b‖) := by
          field_simp [ne_of_gt hb_pos]
        rw [hcancel] at h1
        have h2 : L / (Real.log ‖b‖) ^ 2 ≤ L / 4 :=
          div_le_div_of_nonneg_left hL (by norm_num) hlogb_sq
        have h3 : (L / (Real.log ‖b‖) ^ 2) * (‖a‖ - ‖b‖) ≤ (L / 4) * ‖a - b‖ := by
          calc (L / (Real.log ‖b‖) ^ 2) * (‖a‖ - ‖b‖)
              ≤ (L / 4) * (‖a‖ - ‖b‖) := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hba)
            _ ≤ (L / 4) * ‖a - b‖ := mul_le_mul_of_nonneg_left (norm_sub_norm_le a b) (by linarith)
        exact le_trans h1 h3
      calc |(δ a - δ b) / Real.log ‖a‖⁻¹ + δ b * (logHolderModulus ‖a‖ - logHolderModulus ‖b‖)|
          ≤ |(δ a - δ b) / Real.log ‖a‖⁻¹| +
              |δ b * (logHolderModulus ‖a‖ - logHolderModulus ‖b‖)| := abs_add_le _ _
        _ ≤ (L / 2) * ‖a - b‖ + (L / 4) * ‖a - b‖ := add_le_add hterm1 hterm2
        _ ≤ L * ‖a - b‖ := by nlinarith [norm_nonneg (a - b)]
  refine ⟨r₁, hr₁, fun s s' hs hs' => ?_⟩
  rcases le_total ‖s'‖ ‖s‖ with hle | hle
  · exact hstep s s' hs hs' hle
  · rw [abs_sub_comm, norm_sub_rev]
    exact hstep s' s hs' hs hle

lemma isHolderNearZero_div_log_of_contDiffOn {δ : ℂ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hδ : ContDiffOn ℝ 1 δ (openDisk r₀)) (hδ0 : δ 0 = 0) :
    IsHolderNearZero (fun s : ℂ => if s = 0 then 0 else δ s / Real.log ‖s‖⁻¹) := by
  set r₁ := r₀ / 2
  have hr₁ : 0 < r₁ := half_pos hr₀
  have hr₁_lt : r₁ < r₀ := half_lt_self hr₀
  have hsub : Metric.closedBall (0 : ℂ) r₁ ⊆ openDisk r₀ := by
    intro z hz
    rw [mem_openDisk]
    have : ‖z‖ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    linarith
  have hcont_df : ContinuousOn (fderiv ℝ δ) (Metric.closedBall (0 : ℂ) r₁) := by
    have hcont : ContinuousOn (fderivWithin ℝ δ (openDisk r₀)) (openDisk r₀) :=
      hδ.continuousOn_fderivWithin Metric.isOpen_ball.uniqueDiffOn le_rfl
    refine (hcont.mono hsub).congr fun z hz => ?_
    exact (fderivWithin_of_isOpen (s := openDisk r₀) Metric.isOpen_ball (hsub hz)).symm
  rcases (isCompact_closedBall (0 : ℂ) r₁).exists_bound_of_continuousOn hcont_df with ⟨M, hM⟩
  set L := max M 0
  have hL : 0 ≤ L := le_max_right _ _
  have hlip : ∀ s s' : ℂ, s ∈ openDisk r₁ → s' ∈ openDisk r₁ → |δ s - δ s'| ≤ L * ‖s - s'‖ := by
    intro s s' hs hs'
    have hball_sub : openDisk r₁ ⊆ Metric.closedBall (0 : ℂ) r₁ := Metric.ball_subset_closedBall
    have hdiff : ∀ z ∈ openDisk r₁, DifferentiableAt ℝ δ z := fun z hz =>
      (hδ.differentiableOn one_ne_zero z (hsub (hball_sub hz))).differentiableAt
        (Metric.isOpen_ball.mem_nhds (hsub (hball_sub hz)))
    have hnorm_le : ∀ z ∈ openDisk r₁, ‖fderiv ℝ δ z‖ ≤ L := fun z hz =>
      le_trans (hM z (hball_sub hz)) (le_max_left _ _)
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hnorm_le (convex_ball (0 : ℂ) r₁) hs' hs
    simpa [Real.norm_eq_abs] using hmv
  rcases lipschitz_div_log_of_lipschitz_zero hr₁ hL hδ0 hlip with ⟨r₂, hr₂, hbound⟩
  exact isHolderNearZero_of_lipschitzOn hr₂ hL hbound

lemma isLogHolderNearZero_div_log_of_contDiffOn {δ : ℂ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hδ : ContDiffOn ℝ 1 δ (openDisk r₀)) (hδ0 : δ 0 = 0) :
    IsLogHolderNearZero (fun s : ℂ => if s = 0 then 0 else δ s / Real.log ‖s‖⁻¹) :=
  isLogHolderNearZero_of_isHolderNearZero (isHolderNearZero_div_log_of_contDiffOn hr₀ hδ hδ0)

/-! ### 4. Modulus estimates -/

/-- Complete proof of `LogModulusConcaveAndCoordStepProp` (`LogModulusConcaveAndCoordStepProp`). -/
theorem modulus_estimates : LogModulusConcaveAndCoordStepProp := by
  refine ⟨⟨logHolderModulus_strictMonoOn, logHolderModulus_concaveOn,
    abs_logHolderModulus_sub_le⟩, ?_, ?_⟩
  · intro c hc
    exact ⟨isLogHolderNearZero_const_mul_logHolderModulus c,
      not_isHolderAtZero_const_mul_logHolderModulus hc,
      not_isHolderNearZero_const_mul_logHolderModulus hc⟩
  · intro f sTilde r₀ hr₀ hsTilde h0 hderiv
    exact ⟨isLogHolderNearZero_comp_holo hr₀ hsTilde h0 hderiv,
      isHolderAtZero_comp_holo hr₀ hsTilde h0 hderiv,
      isHolderNearZero_comp_holo hr₀ hsTilde h0 hderiv⟩

end ArchimedeanHeightPairing.NonHolder.Modulus
