module

public import ArchimedeanHeightPairing.NonHolder.Core
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
noncomputable section

/-!
# Concavity and subadditivity of the logarithmic modulus
-/

set_option autoImplicit false

namespace ArchimedeanHeightPairing.NonHolder.Modulus

open Set Filter
open scoped Real Topology
open ArchimedeanHeightPairing.NonHolder.Core

lemma exp_neg_two_pos : (0 : ℝ) < Real.exp (-2) := Real.exp_pos (-2)

lemma exp_neg_two_lt_one : Real.exp (-2) < 1 := by
  rw [Real.exp_lt_one_iff]
  norm_num

lemma logHolderModulus_nonneg (r : ℝ) : 0 ≤ logHolderModulus r := by
  unfold logHolderModulus
  split_ifs with h
  · have hinv : 1 < r⁻¹ := (one_lt_inv₀ h.1).mpr h.2
    exact div_nonneg zero_le_one (le_of_lt (Real.log_pos hinv))
  · exact le_rfl

lemma logHolderModulus_pos {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : 0 < logHolderModulus r := by
  rw [logHolderModulus_of_mem h0 h1]
  have hinv : 1 < r⁻¹ := (one_lt_inv₀ h0).mpr h1
  exact div_pos one_pos (Real.log_pos hinv)

lemma logHolderModulus_eq_neg_log_inv {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    logHolderModulus r = (-Real.log r)⁻¹ := by
  rw [logHolderModulus_of_mem h0 h1, Real.log_inv, one_div]

lemma logHolderModulus_strictMonoOn_Ico_one :
    StrictMonoOn logHolderModulus (Set.Ico (0 : ℝ) 1) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le ha.1 with rfl | ha_pos
  · rw [logHolderModulus_zero]
    exact logHolderModulus_pos hab hb.2
  · have hb_pos : 0 < b := lt_trans ha_pos hab
    rw [logHolderModulus_of_mem ha_pos ha.2, logHolderModulus_of_mem hb_pos hb.2]
    have hlog_b : 0 < Real.log (b⁻¹) := Real.log_pos ((one_lt_inv₀ hb_pos).mpr hb.2)
    have hinv_lt : b⁻¹ < a⁻¹ := (inv_lt_inv₀ hb_pos ha_pos).mpr hab
    have hlog_lt : Real.log (b⁻¹) < Real.log (a⁻¹) :=
      Real.log_lt_log (inv_pos.mpr hb_pos) hinv_lt
    exact one_div_lt_one_div_of_lt hlog_b hlog_lt

lemma logHolderModulus_strictMonoOn :
    StrictMonoOn logHolderModulus (Set.Ico (0 : ℝ) (Real.exp (-2))) :=
  logHolderModulus_strictMonoOn_Ico_one.mono
    (Set.Ico_subset_Ico_right (le_of_lt exp_neg_two_lt_one))

lemma logHolderModulus_monoOn {a b : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) (Real.exp (-2)))
    (hb : b ∈ Set.Ico (0 : ℝ) (Real.exp (-2))) (hab : a ≤ b) :
    logHolderModulus a ≤ logHolderModulus b :=
  logHolderModulus_strictMonoOn.monotoneOn ha hb hab

/-- Exact first derivative of `logHolderModulus` on `(0, 1)`. -/
lemma hasDerivAt_logHolderModulus {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    HasDerivAt logHolderModulus (1 / (r * (Real.log r) ^ 2)) r := by
  have hlog_neg : Real.log r < 0 := Real.log_neg h0 h1
  have hneg_ne : -Real.log r ≠ 0 := neg_ne_zero.mpr (ne_of_lt hlog_neg)
  have hr_ne : r ≠ 0 := ne_of_gt h0
  have h_eq : logHolderModulus =ᶠ[𝓝 r] fun x => (-Real.log x)⁻¹ := by
    filter_upwards [Ioo_mem_nhds h0 h1] with x hx
    exact logHolderModulus_eq_neg_log_inv hx.1 hx.2
  have h1' : HasDerivAt (fun x : ℝ => -Real.log x) (-r⁻¹) r :=
    (Real.hasDerivAt_log hr_ne).neg
  have h2' : HasDerivAt (fun x : ℝ => (-Real.log x)⁻¹) (-(-r⁻¹) / (-Real.log r) ^ 2) r :=
    h1'.inv hneg_ne
  have hsimp : -(-r⁻¹) / (-Real.log r) ^ 2 = 1 / (r * (Real.log r) ^ 2) := by
    field_simp [hr_ne, ne_of_lt hlog_neg]
  rw [hsimp] at h2'
  exact h2'.congr_of_eventuallyEq h_eq

lemma deriv_logHolderModulus {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    deriv logHolderModulus r = 1 / (r * (Real.log r) ^ 2) :=
  (hasDerivAt_logHolderModulus h0 h1).deriv

/-- On `(0, e^{-2})`, `r ↦ 1 / (r * (log r)^2)` has negative derivative, hence is antitone. -/
lemma hasDerivAt_deriv_logHolderModulus {r : ℝ} (h0 : 0 < r) (h1 : r < Real.exp (-2)) :
    HasDerivAt (fun x : ℝ => 1 / (x * (Real.log x) ^ 2))
      (-(Real.log r + 2) / (r ^ 2 * (Real.log r) ^ 3)) r := by
  have hr1 : r < 1 := lt_trans h1 exp_neg_two_lt_one
  have hr_ne : r ≠ 0 := ne_of_gt h0
  have hlog_ne : Real.log r ≠ 0 := ne_of_lt (Real.log_neg h0 hr1)
  have hden_ne : r * (Real.log r) ^ 2 ≠ 0 := mul_ne_zero hr_ne (pow_ne_zero 2 hlog_ne)
  have hlog2 : HasDerivAt (fun x : ℝ => (Real.log x) ^ 2) (2 * Real.log r * r⁻¹) r := by
    have h := (Real.hasDerivAt_log hr_ne).pow 2
    convert h using 1
    ring
  have hprod : HasDerivAt (fun x : ℝ => x * (Real.log x) ^ 2)
      (1 * (Real.log r) ^ 2 + r * (2 * Real.log r * r⁻¹)) r :=
    (hasDerivAt_id r).mul hlog2
  have hinv : HasDerivAt (fun x : ℝ => (x * (Real.log x) ^ 2)⁻¹)
      (-(1 * (Real.log r) ^ 2 + r * (2 * Real.log r * r⁻¹)) / (r * (Real.log r) ^ 2) ^ 2) r :=
    hprod.inv hden_ne
  have hsimp :
      -(1 * (Real.log r) ^ 2 + r * (2 * Real.log r * r⁻¹)) / (r * (Real.log r) ^ 2) ^ 2 =
        -(Real.log r + 2) / (r ^ 2 * (Real.log r) ^ 3) := by
    field_simp [hr_ne, hlog_ne]
  rw [hsimp] at hinv
  simpa [one_div] using hinv

lemma antitoneOn_deriv_logHolderModulus :
    AntitoneOn (deriv logHolderModulus) (Set.Ioo (0 : ℝ) (Real.exp (-2))) := by
  have haux : AntitoneOn (fun x : ℝ => 1 / (x * (Real.log x) ^ 2))
      (Set.Ioo (0 : ℝ) (Real.exp (-2))) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 (Real.exp (-2)))
    · intro x hx
      exact (hasDerivAt_deriv_logHolderModulus hx.1 hx.2).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact (hasDerivAt_deriv_logHolderModulus hx.1 hx.2).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      rw [(hasDerivAt_deriv_logHolderModulus hx.1 hx.2).deriv]
      have hlog_lt : Real.log x < -2 := by
        have := Real.log_lt_log hx.1 hx.2
        rwa [Real.log_exp] at this
      have hnum_pos : 0 < -(Real.log x + 2) := by linarith
      have hlog_neg : Real.log x < 0 := by linarith
      have hpow_neg : (Real.log x) ^ 3 < 0 := by
        have hsq : 0 < (Real.log x) ^ 2 := sq_pos_of_neg hlog_neg
        have : (Real.log x) ^ 3 = (Real.log x) ^ 2 * Real.log x := by ring
        rw [this]
        exact mul_neg_of_pos_of_neg hsq hlog_neg
      have hden_neg : x ^ 2 * (Real.log x) ^ 3 < 0 :=
        mul_neg_of_pos_of_neg (sq_pos_of_pos hx.1) hpow_neg
      exact le_of_lt (div_neg_of_pos_of_neg hnum_pos hden_neg)
  intro x hx y hy hxy
  rw [deriv_logHolderModulus hx.1 (lt_trans hx.2 exp_neg_two_lt_one),
      deriv_logHolderModulus hy.1 (lt_trans hy.2 exp_neg_two_lt_one)]
  exact haux hx hy hxy

lemma logHolderModulus_concaveOn_Ioo :
    ConcaveOn ℝ (Set.Ioo (0 : ℝ) (Real.exp (-2))) logHolderModulus := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ioo 0 (Real.exp (-2)))
  · intro x hx
    exact (hasDerivAt_logHolderModulus hx.1 (lt_trans hx.2 exp_neg_two_lt_one)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    exact (hasDerivAt_logHolderModulus hx.1 (lt_trans hx.2 exp_neg_two_lt_one)).differentiableAt.differentiableWithinAt
  · simpa [interior_Ioo] using antitoneOn_deriv_logHolderModulus

/-- Elementary endpoint concavity inequality: `t * g(y) ≤ g(t * y)` for `t ∈ (0, 1)`, `y ∈ (0, e^{-2})`. -/
lemma mul_logHolderModulus_le {t y : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hy0 : 0 < y) (hy1 : y < Real.exp (-2)) :
    t * logHolderModulus y ≤ logHolderModulus (t * y) := by
  have hy_lt1 : y < 1 := lt_trans hy1 exp_neg_two_lt_one
  have hty0 : 0 < t * y := mul_pos ht0 hy0
  have hty1 : t * y < 1 := by nlinarith
  rw [logHolderModulus_eq_neg_log_inv hy0 hy_lt1, logHolderModulus_eq_neg_log_inv hty0 hty1]
  have hlogy : Real.log y < -2 := by
    have := Real.log_lt_log hy0 hy1
    rwa [Real.log_exp] at this
  have hlogt : Real.log t < 0 := Real.log_neg ht0 ht1
  have hneg_logy : 0 < -Real.log y := by linarith
  have hneg_logty : 0 < -Real.log (t * y) := by
    rw [Real.log_mul (ne_of_gt ht0) (ne_of_gt hy0)]
    linarith
  rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ hneg_logy hneg_logty]
  rw [Real.log_mul (ne_of_gt ht0) (ne_of_gt hy0)]
  have hlog_inv_t : Real.log t⁻¹ ≤ t⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ht0)
  have ht_neg_logt : t * (-Real.log t) ≤ 1 - t := by
    have h1 : -Real.log t = Real.log t⁻¹ := (Real.log_inv t).symm
    rw [h1]
    calc t * Real.log t⁻¹ ≤ t * (t⁻¹ - 1) := mul_le_mul_of_nonneg_left hlog_inv_t (le_of_lt ht0)
      _ = 1 - t := by field_simp [ne_of_gt ht0]
  have h1mt : 0 ≤ 1 - t := by linarith
  nlinarith

lemma logHolderModulus_concaveOn :
    ConcaveOn ℝ (Set.Ico (0 : ℝ) (Real.exp (-2))) logHolderModulus := by
  refine ⟨convex_Ico 0 (Real.exp (-2)), ?_⟩
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simp [hb1]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    simp [ha1]
  have ha1 : a < 1 := by linarith
  have hb1 : b < 1 := by linarith
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
    · simp [logHolderModulus_zero]
    · simp only [smul_eq_mul, mul_zero, zero_add, logHolderModulus_zero]
      exact mul_logHolderModulus_le hb_pos hb1 hy_pos hy.2
  · rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
    · simp only [smul_eq_mul, mul_zero, add_zero, logHolderModulus_zero]
      exact mul_logHolderModulus_le ha_pos ha1 hx_pos hx.2
    · exact logHolderModulus_concaveOn_Ioo.2 ⟨hx_pos, hx.2⟩ ⟨hy_pos, hy.2⟩ ha hb hab

/-- Subadditivity of `logHolderModulus` on `[0, e^{-2})`. -/
lemma logHolderModulus_subadditive {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v < Real.exp (-2)) :
    logHolderModulus (u + v) ≤ logHolderModulus u + logHolderModulus v := by
  rcases eq_or_lt_of_le (add_nonneg hu hv) with hzero | hpos
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hu0, hv0, logHolderModulus_zero]
  · set s := u + v
    have hs_mem : s ∈ Set.Ico (0 : ℝ) (Real.exp (-2)) := ⟨le_of_lt hpos, huv⟩
    have h0_mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (Real.exp (-2)) := ⟨le_rfl, exp_neg_two_pos⟩
    have htu : 0 ≤ u / s := div_nonneg hu (le_of_lt hpos)
    have htv : 0 ≤ v / s := div_nonneg hv (le_of_lt hpos)
    have hsum : u / s + v / s = 1 := by
      rw [← add_div, div_self (ne_of_gt hpos)]
    have hu_ge : (u / s) * logHolderModulus s ≤ logHolderModulus u := by
      have h := logHolderModulus_concaveOn.2 hs_mem h0_mem htu htv hsum
      have hcomb : (u / s) * s + (v / s) * 0 = u := by
        simp [div_mul_cancel₀ _ (ne_of_gt hpos)]
      simp only [smul_eq_mul, logHolderModulus_zero, mul_zero, add_zero] at h
      rwa [show u / s * s = u by exact div_mul_cancel₀ _ (ne_of_gt hpos)] at h
    have hv_ge : (v / s) * logHolderModulus s ≤ logHolderModulus v := by
      have h := logHolderModulus_concaveOn.2 hs_mem h0_mem htv htu (by linarith)
      simp only [smul_eq_mul, logHolderModulus_zero, mul_zero, add_zero] at h
      rwa [show v / s * s = v by exact div_mul_cancel₀ _ (ne_of_gt hpos)] at h
    calc logHolderModulus s = (u / s + v / s) * logHolderModulus s := by rw [hsum, one_mul]
      _ = (u / s) * logHolderModulus s + (v / s) * logHolderModulus s := add_mul _ _ _
      _ ≤ logHolderModulus u + logHolderModulus v := add_le_add hu_ge hv_ge

/-- Modulus inequality `|g(‖s‖) - g(‖s'‖)| ≤ g(‖s - s'‖)` on `𝔻_{e^{-2}/2}`. -/
lemma abs_logHolderModulus_sub_le (s s' : ℂ) (hs : ‖s‖ < Real.exp (-2) / 2)
    (hs' : ‖s'‖ < Real.exp (-2) / 2) :
    |logHolderModulus ‖s‖ - logHolderModulus ‖s'‖| ≤ logHolderModulus ‖s - s'‖ := by
  have hdiff_lt : ‖s - s'‖ < Real.exp (-2) := by
    calc ‖s - s'‖ ≤ ‖s‖ + ‖s'‖ := norm_sub_le s s'
      _ < Real.exp (-2) / 2 + Real.exp (-2) / 2 := add_lt_add hs hs'
      _ = Real.exp (-2) := add_halves _
  have hstep : ∀ a b : ℂ, ‖a‖ < Real.exp (-2) / 2 → ‖b‖ < Real.exp (-2) / 2 →
      ‖b‖ ≤ ‖a‖ → logHolderModulus ‖a‖ - logHolderModulus ‖b‖ ≤ logHolderModulus ‖a - b‖ := by
    intro a b ha hb hba
    have ha_lt : ‖a‖ < Real.exp (-2) := by linarith [exp_neg_two_pos]
    have hsub_nn : 0 ≤ ‖a‖ - ‖b‖ := sub_nonneg.mpr hba
    have hsub_le : ‖a‖ - ‖b‖ ≤ ‖a - b‖ := norm_sub_norm_le a b
    have hsum_eq : ‖b‖ + (‖a‖ - ‖b‖) = ‖a‖ := by ring
    have hsubadd : logHolderModulus ‖a‖ ≤ logHolderModulus ‖b‖ + logHolderModulus (‖a‖ - ‖b‖) := by
      have h := logHolderModulus_subadditive (norm_nonneg b) hsub_nn (by linarith)
      rwa [hsum_eq] at h
    have hdiff_ab_lt : ‖a - b‖ < Real.exp (-2) := by
      calc ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
        _ < Real.exp (-2) / 2 + Real.exp (-2) / 2 := add_lt_add ha hb
        _ = Real.exp (-2) := add_halves _
    have hmono : logHolderModulus (‖a‖ - ‖b‖) ≤ logHolderModulus ‖a - b‖ :=
      logHolderModulus_monoOn ⟨hsub_nn, lt_of_le_of_lt hsub_le hdiff_ab_lt⟩
        ⟨norm_nonneg _, hdiff_ab_lt⟩ hsub_le
    linarith
  rcases le_total ‖s'‖ ‖s‖ with hle | hle
  · have hge : logHolderModulus ‖s'‖ ≤ logHolderModulus ‖s‖ :=
      logHolderModulus_monoOn ⟨norm_nonneg _, by linarith [exp_neg_two_pos]⟩
        ⟨norm_nonneg _, by linarith [exp_neg_two_pos]⟩ hle
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    exact hstep s s' hs hs' hle
  · have hge : logHolderModulus ‖s‖ ≤ logHolderModulus ‖s'‖ :=
      logHolderModulus_monoOn ⟨norm_nonneg _, by linarith [exp_neg_two_pos]⟩
        ⟨norm_nonneg _, by linarith [exp_neg_two_pos]⟩ hle
    rw [abs_of_nonpos (sub_nonpos.mpr hge), neg_sub, norm_sub_rev]
    exact hstep s' s hs' hs hle

/-- Multiplicative scaling bound: for any `K > 0`, `g(K r) ≤ 2 g(r)` for sufficiently small `r ≥ 0`. -/
lemma logHolderModulus_mul_le {K : ℝ} (hK : 0 < K) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ r : ℝ, 0 ≤ r → r < δ →
      logHolderModulus (K * r) ≤ 2 * logHolderModulus r := by
  by_cases hK1 : K ≤ 1
  · refine ⟨Real.exp (-2), exp_neg_two_pos, exp_neg_two_lt_one, fun r hr0 hr => ?_⟩
    have hKr0 : 0 ≤ K * r := mul_nonneg (le_of_lt hK) hr0
    have hKr_le : K * r ≤ r := mul_le_of_le_one_left hr0 hK1
    have h1 : logHolderModulus (K * r) ≤ logHolderModulus r :=
      logHolderModulus_monoOn ⟨hKr0, lt_of_le_of_lt hKr_le hr⟩ ⟨hr0, hr⟩ hKr_le
    linarith [logHolderModulus_nonneg r]
  · push Not at hK1
    set δ := min (Real.exp (-2)) (1 / K ^ 2)
    have hK2_pos : 0 < K ^ 2 := sq_pos_of_pos hK
    have hδ_pos : 0 < δ := lt_min exp_neg_two_pos (div_pos one_pos hK2_pos)
    have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) exp_neg_two_lt_one
    refine ⟨δ, hδ_pos, hδ_lt1, fun r hr0 hr => ?_⟩
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · simp [logHolderModulus_zero]
    · have hr_lt_K2 : r < 1 / K ^ 2 := lt_of_lt_of_le hr (min_le_right _ _)
      have hr_lt1 : r < 1 := lt_trans hr hδ_lt1
      have hKr_pos : 0 < K * r := mul_pos hK hr_pos
      have hKr_lt1 : K * r < 1 := by
        have h1 : K * r < K * (1 / K ^ 2) := mul_lt_mul_of_pos_left hr_lt_K2 hK
        have h2 : K * (1 / K ^ 2) = 1 / K := by field_simp [ne_of_gt hK]
        have h3 : 1 / K < 1 := (div_lt_one hK).mpr hK1
        linarith
      rw [logHolderModulus_of_mem hKr_pos hKr_lt1, logHolderModulus_of_mem hr_pos hr_lt1]
      have hlog_r_pos : 0 < Real.log r⁻¹ := Real.log_pos ((one_lt_inv₀ hr_pos).mpr hr_lt1)
      have hlog_Kr_pos : 0 < Real.log (K * r)⁻¹ := Real.log_pos ((one_lt_inv₀ hKr_pos).mpr hKr_lt1)
      have hK2_lt_inv : K ^ 2 < r⁻¹ := by
        rw [lt_inv_comm₀ hK2_pos hr_pos]
        simpa [one_div] using hr_lt_K2
      have h2logK : 2 * Real.log K < Real.log r⁻¹ := by
        have h := Real.log_lt_log hK2_pos hK2_lt_inv
        rwa [Real.log_pow, Nat.cast_ofNat] at h
      have hlog_split : Real.log (K * r)⁻¹ = Real.log r⁻¹ - Real.log K := by
        rw [mul_inv, Real.log_mul (inv_ne_zero (ne_of_gt hK)) (inv_ne_zero (ne_of_gt hr_pos)),
            Real.log_inv]
        ring
      have hhalf : Real.log r⁻¹ / 2 ≤ Real.log (K * r)⁻¹ := by linarith
      rw [mul_one_div, div_le_div_iff₀ hlog_Kr_pos hlog_r_pos]
      linarith

/-! ### Algebra of `IsLogHolderNearZero`, `IsHolderNearZero`, and `IsHolderAtZero` -/

lemma rpow_le_inv_mul_logHolderModulus {r γ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hγ : 0 < γ) :
    r ^ γ ≤ (1 / γ) * logHolderModulus r := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp [Real.zero_rpow (ne_of_gt hγ), logHolderModulus_zero]
  · rw [logHolderModulus_of_mem hr_pos hr1]
    set x := Real.log r⁻¹
    have hx_pos : 0 < x := Real.log_pos ((one_lt_inv₀ hr_pos).mpr hr1)
    have hrx : r ^ γ = (Real.exp (γ * x))⁻¹ := by
      rw [← Real.exp_neg, Real.rpow_def_of_pos hr_pos]
      congr 1
      simp only [x, Real.log_inv]
      ring
    have hexp : γ * x ≤ Real.exp (γ * x) := by linarith [Real.add_one_le_exp (γ * x)]
    have hγx_pos : 0 < γ * x := mul_pos hγ hx_pos
    rw [hrx, one_div_mul_one_div, one_div]
    exact inv_anti₀ hγx_pos hexp

lemma isLogHolderNearZero_of_isHolderNearZero {f : ℂ → ℝ} (hf : IsHolderNearZero f) :
    IsLogHolderNearZero f := by
  rcases hf with ⟨δ, hδ, C, γ, hC, hγ, hbound⟩
  set δ' := min δ (1 / 3 : ℝ)
  have hδ'_pos : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'_lt1 : δ' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨δ', hδ'_pos, hδ'_lt1, C / γ, div_nonneg hC (le_of_lt hγ), fun s s' hs hs' => ?_⟩
  have hsδ : s ∈ openDisk δ := openDisk_mono (min_le_left _ _) hs
  have hs'δ : s' ∈ openDisk δ := openDisk_mono (min_le_left _ _) hs'
  have hdiff_lt1 : ‖s - s'‖ < 1 := by
    have h1 : ‖s‖ < 1 / 3 := lt_of_lt_of_le (mem_openDisk.mp hs) (min_le_right _ _)
    have h2 : ‖s'‖ < 1 / 3 := lt_of_lt_of_le (mem_openDisk.mp hs') (min_le_right _ _)
    calc ‖s - s'‖ ≤ ‖s‖ + ‖s'‖ := norm_sub_le s s'
      _ < 1 / 3 + 1 / 3 := add_lt_add h1 h2
      _ < 1 := by norm_num
  calc |f s - f s'| ≤ C * ‖s - s'‖ ^ γ := hbound s s' hsδ hs'δ
    _ ≤ C * ((1 / γ) * logHolderModulus ‖s - s'‖) :=
        mul_le_mul_of_nonneg_left (rpow_le_inv_mul_logHolderModulus (norm_nonneg _) hdiff_lt1 hγ) hC
    _ = (C / γ) * logHolderModulus ‖s - s'‖ := by ring

lemma isHolderNearZero_of_lipschitzOn {f : ℂ → ℝ} {δ L : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    (hlip : ∀ s s' : ℂ, s ∈ openDisk δ → s' ∈ openDisk δ → |f s - f s'| ≤ L * ‖s - s'‖) :
    IsHolderNearZero f :=
  ⟨δ, hδ, L, 1, hL, one_pos, fun s s' hs hs' => by simpa [Real.rpow_one] using hlip s s' hs hs'⟩

lemma isLogHolderNearZero_of_lipschitzOn {f : ℂ → ℝ} {δ L : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    (hlip : ∀ s s' : ℂ, s ∈ openDisk δ → s' ∈ openDisk δ → |f s - f s'| ≤ L * ‖s - s'‖) :
    IsLogHolderNearZero f :=
  isLogHolderNearZero_of_isHolderNearZero (isHolderNearZero_of_lipschitzOn hδ hL hlip)

lemma isHolderNearZero_of_contDiffOn {f : ℂ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hf : ContDiffOn ℝ 1 f (openDisk r₀)) : IsHolderNearZero f := by
  set r₁ := r₀ / 2
  have hr₁ : 0 < r₁ := half_pos hr₀
  have hr₁_lt : r₁ < r₀ := half_lt_self hr₀
  have hsub : Metric.closedBall (0 : ℂ) r₁ ⊆ openDisk r₀ := by
    intro z hz
    rw [mem_openDisk]
    have : ‖z‖ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    linarith
  have hcont_df : ContinuousOn (fderiv ℝ f) (Metric.closedBall (0 : ℂ) r₁) := by
    have hcont : ContinuousOn (fderivWithin ℝ f (openDisk r₀)) (openDisk r₀) :=
      hf.continuousOn_fderivWithin Metric.isOpen_ball.uniqueDiffOn le_rfl
    refine (hcont.mono hsub).congr fun z hz => ?_
    exact (fderivWithin_of_isOpen (s := openDisk r₀) Metric.isOpen_ball (hsub hz)).symm
  rcases (isCompact_closedBall (0 : ℂ) r₁).exists_bound_of_continuousOn hcont_df with ⟨M, hM⟩
  set L := max M 0
  have hL : 0 ≤ L := le_max_right _ _
  refine isHolderNearZero_of_lipschitzOn hr₁ hL fun s s' hs hs' => ?_
  have hball_sub : openDisk r₁ ⊆ Metric.closedBall (0 : ℂ) r₁ := Metric.ball_subset_closedBall
  have hdiff : ∀ z ∈ openDisk r₁, DifferentiableAt ℝ f z := fun z hz =>
    (hf.differentiableOn one_ne_zero z (hsub (hball_sub hz))).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hsub (hball_sub hz)))
  have hnorm_le : ∀ z ∈ openDisk r₁, ‖fderiv ℝ f z‖ ≤ L := fun z hz =>
    le_trans (hM z (hball_sub hz)) (le_max_left _ _)
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hnorm_le (convex_ball (0 : ℂ) r₁) hs' hs
  simpa [Real.norm_eq_abs] using hmv

lemma isLogHolderNearZero_of_contDiffOn {f : ℂ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hf : ContDiffOn ℝ 1 f (openDisk r₀)) : IsLogHolderNearZero f :=
  isLogHolderNearZero_of_isHolderNearZero (isHolderNearZero_of_contDiffOn hr₀ hf)

lemma isLogHolderNearZero_const (c : ℝ) : IsLogHolderNearZero (fun _ : ℂ => c) :=
  ⟨1 / 2, by norm_num, by norm_num, 0, le_rfl, fun _ _ _ _ => by simp⟩

lemma isHolderNearZero_const (c : ℝ) : IsHolderNearZero (fun _ : ℂ => c) :=
  ⟨1, one_pos, 0, 1, le_rfl, one_pos, fun _ _ _ _ => by simp⟩

lemma isHolderAtZero_const (c : ℝ) : IsHolderAtZero (fun _ : ℂ => c) :=
  isHolderAtZero_of_isHolderNearZero (isHolderNearZero_const c)

lemma isLogHolderNearZero_const_mul_logHolderModulus (c : ℝ) :
    IsLogHolderNearZero (fun s : ℂ => c * logHolderModulus ‖s‖) := by
  refine ⟨Real.exp (-2) / 2, half_pos exp_neg_two_pos,
    by linarith [exp_neg_two_lt_one], |c|, abs_nonneg c, fun s s' hs hs' => ?_⟩
  rw [mem_openDisk] at hs hs'
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_logHolderModulus_sub_le s s' hs hs') (abs_nonneg c)

lemma isLogHolderNearZero_const_mul {f : ℂ → ℝ} (hf : IsLogHolderNearZero f) (c : ℝ) :
    IsLogHolderNearZero (fun s => c * f s) := by
  rcases hf with ⟨δ, hδ, hδ1, C, hC, hbound⟩
  refine ⟨δ, hδ, hδ1, |c| * C, mul_nonneg (abs_nonneg c) hC, fun s s' hs hs' => ?_⟩
  calc |c * f s - c * f s'| = |c| * |f s - f s'| := by rw [← mul_sub, abs_mul]
    _ ≤ |c| * (C * logHolderModulus ‖s - s'‖) :=
        mul_le_mul_of_nonneg_left (hbound s s' hs hs') (abs_nonneg c)
    _ = |c| * C * logHolderModulus ‖s - s'‖ := by ring

lemma isLogHolderNearZero_neg {f : ℂ → ℝ} (hf : IsLogHolderNearZero f) :
    IsLogHolderNearZero (fun s => -f s) := by
  simpa using isLogHolderNearZero_const_mul hf (-1)

lemma isLogHolderNearZero_add {f g : ℂ → ℝ} (hf : IsLogHolderNearZero f)
    (hg : IsLogHolderNearZero g) : IsLogHolderNearZero (fun s => f s + g s) := by
  rcases hf with ⟨δ₁, hδ₁, hδ₁1, C₁, hC₁, hb₁⟩
  rcases hg with ⟨δ₂, hδ₂, hδ₂1, C₂, hC₂, hb₂⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, lt_of_le_of_lt (min_le_left _ _) hδ₁1,
    C₁ + C₂, add_nonneg hC₁ hC₂, fun s s' hs hs' => ?_⟩
  have h1 := hb₁ s s' (openDisk_mono (min_le_left _ _) hs) (openDisk_mono (min_le_left _ _) hs')
  have h2 := hb₂ s s' (openDisk_mono (min_le_right _ _) hs) (openDisk_mono (min_le_right _ _) hs')
  calc |f s + g s - (f s' + g s')| = |(f s - f s') + (g s - g s')| := by ring_nf
    _ ≤ |f s - f s'| + |g s - g s'| := abs_add_le _ _
    _ ≤ C₁ * logHolderModulus ‖s - s'‖ + C₂ * logHolderModulus ‖s - s'‖ := add_le_add h1 h2
    _ = (C₁ + C₂) * logHolderModulus ‖s - s'‖ := by ring

lemma isLogHolderNearZero_sub {f g : ℂ → ℝ} (hf : IsLogHolderNearZero f)
    (hg : IsLogHolderNearZero g) : IsLogHolderNearZero (fun s => f s - g s) := by
  simpa [sub_eq_add_neg] using isLogHolderNearZero_add hf (isLogHolderNearZero_neg hg)

lemma isLogHolderNearZero_congr_on {f g : ℂ → ℝ} {r : ℝ} (hr : 0 < r)
    (hfg : ∀ s ∈ openDisk r, f s = g s) (hf : IsLogHolderNearZero f) :
    IsLogHolderNearZero g := by
  rcases hf with ⟨δ, hδ, hδ1, C, hC, hb⟩
  refine ⟨min δ r, lt_min hδ hr, lt_of_le_of_lt (min_le_left _ _) hδ1, C, hC,
    fun s s' hs hs' => ?_⟩
  rw [← hfg s (openDisk_mono (min_le_right _ _) hs),
      ← hfg s' (openDisk_mono (min_le_right _ _) hs')]
  exact hb s s' (openDisk_mono (min_le_left _ _) hs) (openDisk_mono (min_le_left _ _) hs')

lemma isHolderAtZero_const_mul {f : ℂ → ℝ} (hf : IsHolderAtZero f) (c : ℝ) :
    IsHolderAtZero (fun s => c * f s) := by
  rcases hf with ⟨δ, hδ, C, γ, hC, hγ, hb⟩
  refine ⟨δ, hδ, |c| * C, γ, mul_nonneg (abs_nonneg c) hC, hγ, fun s hs => ?_⟩
  calc |c * f s - c * f 0| = |c| * |f s - f 0| := by rw [← mul_sub, abs_mul]
    _ ≤ |c| * (C * ‖s‖ ^ γ) := mul_le_mul_of_nonneg_left (hb s hs) (abs_nonneg c)
    _ = |c| * C * ‖s‖ ^ γ := by ring

lemma isHolderAtZero_neg {f : ℂ → ℝ} (hf : IsHolderAtZero f) :
    IsHolderAtZero (fun s => -f s) := by
  simpa using isHolderAtZero_const_mul hf (-1)

lemma isHolderAtZero_add {f g : ℂ → ℝ} (hf : IsHolderAtZero f) (hg : IsHolderAtZero g) :
    IsHolderAtZero (fun s => f s + g s) := by
  rcases hf with ⟨δ₁, hδ₁, C₁, γ₁, hC₁, hγ₁, hb₁⟩
  rcases hg with ⟨δ₂, hδ₂, C₂, γ₂, hC₂, hγ₂, hb₂⟩
  set δ := min (min δ₁ δ₂) 1
  set γ := min γ₁ γ₂
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) one_pos
  have hγ : 0 < γ := lt_min hγ₁ hγ₂
  refine ⟨δ, hδ, C₁ + C₂, γ, add_nonneg hC₁ hC₂, hγ, fun s hs => ?_⟩
  have hs₁ : s ∈ openDisk δ₁ :=
    openDisk_mono (le_trans (min_le_left _ _) (min_le_left _ _)) hs
  have hs₂ : s ∈ openDisk δ₂ :=
    openDisk_mono (le_trans (min_le_left _ _) (min_le_right _ _)) hs
  have hnorm_le1 : ‖s‖ ≤ 1 := le_of_lt (lt_of_lt_of_le (mem_openDisk.mp hs) (min_le_right _ _))
  have hr1 : ‖s‖ ^ γ₁ ≤ ‖s‖ ^ γ :=
    Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg s) hnorm_le1 (le_of_lt hγ) (min_le_left _ _)
  have hr2 : ‖s‖ ^ γ₂ ≤ ‖s‖ ^ γ :=
    Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg s) hnorm_le1 (le_of_lt hγ) (min_le_right _ _)
  calc |f s + g s - (f 0 + g 0)| = |(f s - f 0) + (g s - g 0)| := by ring_nf
    _ ≤ |f s - f 0| + |g s - g 0| := abs_add_le _ _
    _ ≤ C₁ * ‖s‖ ^ γ₁ + C₂ * ‖s‖ ^ γ₂ := add_le_add (hb₁ s hs₁) (hb₂ s hs₂)
    _ ≤ C₁ * ‖s‖ ^ γ + C₂ * ‖s‖ ^ γ :=
        add_le_add (mul_le_mul_of_nonneg_left hr1 hC₁) (mul_le_mul_of_nonneg_left hr2 hC₂)
    _ = (C₁ + C₂) * ‖s‖ ^ γ := by ring

lemma isHolderAtZero_sub {f g : ℂ → ℝ} (hf : IsHolderAtZero f) (hg : IsHolderAtZero g) :
    IsHolderAtZero (fun s => f s - g s) := by
  simpa [sub_eq_add_neg] using isHolderAtZero_add hf (isHolderAtZero_neg hg)

lemma isHolderAtZero_congr_on {f g : ℂ → ℝ} {r : ℝ} (hr : 0 < r)
    (hfg : ∀ s ∈ openDisk r, f s = g s) (hf : IsHolderAtZero f) : IsHolderAtZero g := by
  rcases hf with ⟨δ, hδ, C, γ, hC, hγ, hb⟩
  refine ⟨min δ r, lt_min hδ hr, C, γ, hC, hγ, fun s hs => ?_⟩
  rw [← hfg s (openDisk_mono (min_le_right _ _) hs), ← hfg 0 (zero_mem_openDisk hr)]
  exact hb s (openDisk_mono (min_le_left _ _) hs)

lemma isHolderNearZero_const_mul {f : ℂ → ℝ} (hf : IsHolderNearZero f) (c : ℝ) :
    IsHolderNearZero (fun s => c * f s) := by
  rcases hf with ⟨δ, hδ, C, γ, hC, hγ, hb⟩
  refine ⟨δ, hδ, |c| * C, γ, mul_nonneg (abs_nonneg c) hC, hγ, fun s s' hs hs' => ?_⟩
  calc |c * f s - c * f s'| = |c| * |f s - f s'| := by rw [← mul_sub, abs_mul]
    _ ≤ |c| * (C * ‖s - s'‖ ^ γ) := mul_le_mul_of_nonneg_left (hb s s' hs hs') (abs_nonneg c)
    _ = |c| * C * ‖s - s'‖ ^ γ := by ring

lemma isHolderNearZero_neg {f : ℂ → ℝ} (hf : IsHolderNearZero f) :
    IsHolderNearZero (fun s => -f s) := by
  simpa using isHolderNearZero_const_mul hf (-1)

lemma isHolderNearZero_add {f g : ℂ → ℝ} (hf : IsHolderNearZero f) (hg : IsHolderNearZero g) :
    IsHolderNearZero (fun s => f s + g s) := by
  rcases hf with ⟨δ₁, hδ₁, C₁, γ₁, hC₁, hγ₁, hb₁⟩
  rcases hg with ⟨δ₂, hδ₂, C₂, γ₂, hC₂, hγ₂, hb₂⟩
  set δ := min (min δ₁ δ₂) (1 / 2 : ℝ)
  set γ := min γ₁ γ₂
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (by norm_num)
  have hγ : 0 < γ := lt_min hγ₁ hγ₂
  refine ⟨δ, hδ, C₁ + C₂, γ, add_nonneg hC₁ hC₂, hγ, fun s s' hs hs' => ?_⟩
  have hs₁ : s ∈ openDisk δ₁ :=
    openDisk_mono (le_trans (min_le_left _ _) (min_le_left _ _)) hs
  have hs'₁ : s' ∈ openDisk δ₁ :=
    openDisk_mono (le_trans (min_le_left _ _) (min_le_left _ _)) hs'
  have hs₂ : s ∈ openDisk δ₂ :=
    openDisk_mono (le_trans (min_le_left _ _) (min_le_right _ _)) hs
  have hs'₂ : s' ∈ openDisk δ₂ :=
    openDisk_mono (le_trans (min_le_left _ _) (min_le_right _ _)) hs'
  have hdiff_le1 : ‖s - s'‖ ≤ 1 := by
    have h1 : ‖s‖ < 1 / 2 := lt_of_lt_of_le (mem_openDisk.mp hs) (min_le_right _ _)
    have h2 : ‖s'‖ < 1 / 2 := lt_of_lt_of_le (mem_openDisk.mp hs') (min_le_right _ _)
    linarith [norm_sub_le s s']
  have hr1 : ‖s - s'‖ ^ γ₁ ≤ ‖s - s'‖ ^ γ :=
    Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hdiff_le1 (le_of_lt hγ) (min_le_left _ _)
  have hr2 : ‖s - s'‖ ^ γ₂ ≤ ‖s - s'‖ ^ γ :=
    Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hdiff_le1 (le_of_lt hγ) (min_le_right _ _)
  calc |f s + g s - (f s' + g s')| = |(f s - f s') + (g s - g s')| := by ring_nf
    _ ≤ |f s - f s'| + |g s - g s'| := abs_add_le _ _
    _ ≤ C₁ * ‖s - s'‖ ^ γ₁ + C₂ * ‖s - s'‖ ^ γ₂ := add_le_add (hb₁ s s' hs₁ hs'₁) (hb₂ s s' hs₂ hs'₂)
    _ ≤ C₁ * ‖s - s'‖ ^ γ + C₂ * ‖s - s'‖ ^ γ :=
        add_le_add (mul_le_mul_of_nonneg_left hr1 hC₁) (mul_le_mul_of_nonneg_left hr2 hC₂)
    _ = (C₁ + C₂) * ‖s - s'‖ ^ γ := by ring

lemma isHolderNearZero_sub {f g : ℂ → ℝ} (hf : IsHolderNearZero f) (hg : IsHolderNearZero g) :
    IsHolderNearZero (fun s => f s - g s) := by
  simpa [sub_eq_add_neg] using isHolderNearZero_add hf (isHolderNearZero_neg hg)

lemma isHolderNearZero_congr_on {f g : ℂ → ℝ} {r : ℝ} (hr : 0 < r)
    (hfg : ∀ s ∈ openDisk r, f s = g s) (hf : IsHolderNearZero f) : IsHolderNearZero g := by
  rcases hf with ⟨δ, hδ, C, γ, hC, hγ, hb⟩
  refine ⟨min δ r, lt_min hδ hr, C, γ, hC, hγ, fun s s' hs hs' => ?_⟩
  rw [← hfg s (openDisk_mono (min_le_right _ _) hs),
      ← hfg s' (openDisk_mono (min_le_right _ _) hs')]
  exact hb s s' (openDisk_mono (min_le_left _ _) hs) (openDisk_mono (min_le_left _ _) hs')

end ArchimedeanHeightPairing.NonHolder.Modulus
