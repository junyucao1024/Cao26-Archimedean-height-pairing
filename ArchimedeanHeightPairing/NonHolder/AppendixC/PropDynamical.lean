module

public import ArchimedeanHeightPairing.NonHolder.Core
public import ArchimedeanHeightPairing.NonHolder.Modulus
public import ArchimedeanHeightPairing.NonHolder.AppendixC.HarmonicRemovable
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
noncomputable section

/-!
# Regularity of a dynamical potential with harmonic remainder
-/

set_option autoImplicit false

namespace ArchimedeanHeightPairing.NonHolder.AppendixC

open ArchimedeanHeightPairing.NonHolder.Core ArchimedeanHeightPairing.NonHolder.Modulus InnerProductSpace Metric Set Filter
open scoped ContDiff Real Topology

section LocalNthRootAndPotential

/-- Local holomorphic `n`-th root base coordinate: given `1 ≤ n` and a holomorphic unit `ψ` on
`openDisk ε₀`, there exist `0 < ε₁ ≤ ε₀` and holomorphic `sTilde : ℂ → ℂ` on `openDisk ε₁`
with `sTilde 0 = 0`, `deriv sTilde 0 ≠ 0`, and `(sTilde s) ^ n = s ^ n * ψ s` on `openDisk ε₁`. -/
private lemma exists_local_nth_root_coord {n : ℕ} {ε₀ : ℝ} {ψ : ℂ → ℂ}
    (hn : 1 ≤ n) (hε₀ : 0 < ε₀) (hψ : IsHolomorphicUnitOn (openDisk ε₀) ψ) :
    ∃ (ε₁ : ℝ) (sTilde : ℂ → ℂ),
      0 < ε₁ ∧ ε₁ ≤ ε₀ ∧
      DifferentiableOn ℂ sTilde (openDisk ε₁) ∧
      sTilde 0 = 0 ∧ deriv sTilde 0 ≠ 0 ∧
      (∀ s ∈ openDisk ε₁, (sTilde s) ^ n = s ^ n * ψ s) := by
  have hψ0 : ψ 0 ≠ 0 := hψ.2 0 (zero_mem_openDisk hε₀)
  let r : ℂ → ℂ := fun s => ψ s / ψ 0
  have hr_diff : DifferentiableOn ℂ r (openDisk ε₀) := hψ.1.div_const (ψ 0)
  have hr0 : r 0 = 1 := div_self hψ0
  have hr_cont0 : ContinuousAt r 0 :=
    hr_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (zero_mem_openDisk hε₀))
  have hball_nhds : r ⁻¹' Metric.ball (1 : ℂ) (1 / 2) ∈ 𝓝 (0 : ℂ) :=
    hr_cont0.preimage_mem_nhds (hr0 ▸ isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hball_nhds
  let ε₁ : ℝ := min ε₀ δ
  have hε₁_pos : 0 < ε₁ := lt_min hε₀ hδ
  have hε₁_le : ε₁ ≤ ε₀ := min_le_left _ _
  have hr_slit : ∀ s ∈ openDisk ε₁, r s ∈ Complex.slitPlane := by
    intro s hs
    have hsδ : s ∈ Metric.ball (0 : ℂ) δ := openDisk_mono (min_le_right _ _) hs
    have hdist : ‖r s - 1‖ < 1 / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hδ_sub hsδ
    left
    have hre : |(r s - 1).re| ≤ ‖r s - 1‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re, Complex.one_re] at hre
    linarith [(abs_le.mp hre).1]
  let α : ℂ := Complex.exp (Complex.log (ψ 0) / (n : ℂ))
  have hα_ne : α ≠ 0 := Complex.exp_ne_zero _
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hα_pow : α ^ n = ψ 0 := by
    simp only [α, ← Complex.exp_natCast_mul]
    rw [mul_div_cancel₀ _ hn_ne, Complex.exp_log hψ0]
  let w : ℂ → ℂ := fun s => α * Complex.exp (Complex.log (r s) / (n : ℂ))
  let sTilde : ℂ → ℂ := fun s => s * w s
  have hw_diff : DifferentiableOn ℂ w (openDisk ε₁) := by
    intro s hs
    have hr_at : DifferentiableAt ℂ r s :=
      hr_diff.differentiableAt (isOpen_ball.mem_nhds (openDisk_mono hε₁_le hs))
    have hlog_at : DifferentiableAt ℂ (fun z => Complex.log (r z)) s :=
      (Complex.hasDerivAt_log (hr_slit s hs)).differentiableAt.comp s hr_at
    exact (((hlog_at.div_const (n : ℂ)).cexp).const_mul α).differentiableWithinAt
  have hsT_diff : DifferentiableOn ℂ sTilde (openDisk ε₁) := differentiableOn_id.mul hw_diff
  have hw0 : w 0 = α := by
    simp [w, hr0]
  have hderiv0 : deriv sTilde 0 = α := by
    have hw_at : DifferentiableAt ℂ w 0 :=
      hw_diff.differentiableAt (isOpen_ball.mem_nhds (zero_mem_openDisk hε₁_pos))
    have hd : HasDerivAt sTilde (1 * w 0 + 0 * deriv w 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul hw_at.hasDerivAt
    simpa [hw0] using hd.deriv
  refine ⟨ε₁, sTilde, hε₁_pos, hε₁_le, hsT_diff, by simp [sTilde], by rw [hderiv0]; exact hα_ne, ?_⟩
  intro s hs
  have hr_ne : r s ≠ 0 := Complex.slitPlane_ne_zero (hr_slit s hs)
  have hw_pow : (w s) ^ n = ψ s := by
    simp only [w, mul_pow, hα_pow, ← Complex.exp_natCast_mul]
    rw [mul_div_cancel₀ _ hn_ne, Complex.exp_log hr_ne]
    simp only [r]
    exact mul_div_cancel₀ (ψ s) hψ0
  simp only [sTilde, mul_pow, hw_pow]

/-- Continuity of `dynamicalPotentialV m μ (fun z => z ^ n * ψ z)` on the whole disk `openDisk ε₀`. -/
private lemma continuousOn_dynamicalPotentialV {n m : ℕ} {ε₀ : ℝ} {μ ψ : ℂ → ℂ}
    (hn : 1 ≤ n) (hε₀ : 0 < ε₀)
    (hμ : IsHolomorphicUnitOn (openDisk ε₀) μ) (hψ : IsHolomorphicUnitOn (openDisk ε₀) ψ)
    (hq_bd : ∀ s ∈ puncturedDisk ε₀, 0 < ‖s ^ n * ψ s‖ ∧ ‖s ^ n * ψ s‖ < 1) :
    ContinuousOn (dynamicalPotentialV m μ (fun z => z ^ n * ψ z)) (openDisk ε₀) := by
  let q : ℂ → ℂ := fun z => z ^ n * ψ z
  let v : ℂ → ℝ := dynamicalPotentialV m μ q
  intro s hs
  by_cases hs0 : s = 0
  · subst hs0
    rw [continuousWithinAt_iff_continuousAt (s := openDisk ε₀)
      (isOpen_ball.mem_nhds (zero_mem_openDisk hε₀))]
    rw [ContinuousAt, dynamicalPotentialV_zero]
    -- Show v z → 0 as z → 0
    have hμ0 : μ 0 ≠ 0 := hμ.2 0 (zero_mem_openDisk hε₀)
    have hμ_cont : ContinuousAt (fun z => (m : ℝ) ^ 2 * (Real.log ‖μ z‖) ^ 2) 0 := by
      have h1 : ContinuousAt μ 0 :=
        hμ.1.continuousOn.continuousAt (isOpen_ball.mem_nhds (zero_mem_openDisk hε₀))
      exact continuousAt_const.mul
        ((ContinuousAt.comp (g := Real.log) (f := fun z => ‖μ z‖)
          (Real.continuousAt_log (norm_ne_zero_iff.mpr hμ0)) h1.norm).pow 2)
    have hq_cont : ContinuousAt q 0 :=
      (continuousAt_id.pow n).mul
        (hψ.1.continuousOn.continuousAt (isOpen_ball.mem_nhds (zero_mem_openDisk hε₀)))
    have hq0 : q 0 = 0 := by simp [q, zero_pow (by omega : n ≠ 0)]
    have hq_norm0 : Tendsto (fun z => ‖q z‖) (𝓝 (0 : ℂ)) (𝓝 (0 : ℝ)) := by
      simpa [hq0] using hq_cont.norm.tendsto
    have hinv_top : Tendsto (fun z => (‖q z‖)⁻¹) (𝓝[≠] (0 : ℂ)) atTop := by
      refine Tendsto.inv_tendsto_nhdsGT_zero ?_
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hq_norm0.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_ball.mem_nhds (zero_mem_openDisk hε₀))] with z hz1 hz2
      exact (hq_bd z ⟨hz2, hz1⟩).1
    have hlog_top : Tendsto (fun z => Real.log (‖q z‖⁻¹)) (𝓝[≠] (0 : ℂ)) atTop :=
      Real.tendsto_log_atTop.comp hinv_top
    have hquot : Tendsto (fun z => ((m : ℝ) ^ 2 * (Real.log ‖μ z‖) ^ 2) / Real.log (‖q z‖⁻¹))
        (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℝ)) :=
      (hμ_cont.tendsto.mono_left nhdsWithin_le_nhds).div_atTop hlog_top
    have hv_punc : Tendsto v (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℝ)) := by
      refine hquot.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (dynamicalPotentialV_ne_zero m μ q hz).symm
    rw [Metric.tendsto_nhds]
    intro η hη
    have hev := (Metric.tendsto_nhds.mp hv_punc) η hη
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with z hz
    by_cases hz0 : z = 0
    · subst hz0; simpa [v] using hη
    · exact hz hz0
  · have hmem : s ∈ puncturedDisk ε₀ := ⟨hs, hs0⟩
    have hopen : IsOpen (puncturedDisk ε₀) := isOpen_ball.sdiff isClosed_singleton
    have hμ_cont : ContinuousAt μ s := hμ.1.continuousOn.continuousAt (isOpen_ball.mem_nhds hs)
    have hψ_cont : ContinuousAt ψ s := hψ.1.continuousOn.continuousAt (isOpen_ball.mem_nhds hs)
    have hq_cont : ContinuousAt q s := (continuousAt_id.pow n).mul hψ_cont
    have hlog_pos : 0 < Real.log (‖q s‖⁻¹) :=
      Real.log_pos ((one_lt_inv₀ (hq_bd s hmem).1).mpr (hq_bd s hmem).2)
    have hcont_at : ContinuousAt (fun z => ((m : ℝ) ^ 2 * (Real.log ‖μ z‖) ^ 2) / Real.log (‖q z‖⁻¹)) s := by
      have hnum : ContinuousAt (fun z => (m : ℝ) ^ 2 * (Real.log ‖μ z‖) ^ 2) s :=
        continuousAt_const.mul
          ((ContinuousAt.comp (g := Real.log) (f := fun z => ‖μ z‖)
            (Real.continuousAt_log (norm_ne_zero_iff.mpr (hμ.2 s hs))) hμ_cont.norm).pow 2)
      have hden : ContinuousAt (fun z => Real.log (‖q z‖⁻¹)) s :=
        ContinuousAt.comp (g := Real.log) (f := fun z => (‖q z‖)⁻¹)
          (Real.continuousAt_log (inv_ne_zero (ne_of_gt (hq_bd s hmem).1)))
          (hq_cont.norm.inv₀ (ne_of_gt (hq_bd s hmem).1))
      exact hnum.div hden (ne_of_gt hlog_pos)
    have hev : v =ᶠ[𝓝 s] (fun z => ((m : ℝ) ^ 2 * (Real.log ‖μ z‖) ^ 2) / Real.log (‖q z‖⁻¹)) := by
      filter_upwards [hopen.mem_nhds hmem] with z hz
      exact dynamicalPotentialV_ne_zero m μ q hz.2
    exact (hcont_at.congr hev.symm).continuousWithinAt

/-- Regularity & obstruction of `dynamicalPotentialV m μ (fun z => z ^ n * ψ z)`:
it is `IsLogHolderNearZero`, `¬ IsHolderAtZero`, and `¬ IsHolderNearZero` whenever `1 ≤ n`,
`1 ≤ m`, `μ 0 ∈ {2, 2⁻¹}`, and `0 < ‖s^n ψ s‖ < 1` on `puncturedDisk ε₀`. -/
private lemma dynamicalPotentialV_regularity {n m : ℕ} {ε₀ : ℝ} {μ ψ : ℂ → ℂ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hε₀ : 0 < ε₀)
    (hμ : IsHolomorphicUnitOn (openDisk ε₀) μ) (hψ : IsHolomorphicUnitOn (openDisk ε₀) ψ)
    (hμ0 : μ 0 = 2 ∨ μ 0 = (2 : ℂ)⁻¹) :
    let v : ℂ → ℝ := dynamicalPotentialV m μ (fun z => z ^ n * ψ z)
    IsLogHolderNearZero v ∧ ¬ IsHolderAtZero v ∧ ¬ IsHolderNearZero v := by
  intro v
  let q : ℂ → ℂ := fun z => z ^ n * ψ z
  obtain ⟨ε₁, sTilde, hε₁_pos, hε₁_le, hsT_diff, hsT0, hderiv0, hsT_pow⟩ :=
    exists_local_nth_root_coord hn hε₀ hψ
  -- Obtain bi-Lipschitz local inverse sInv for sTilde near 0.
  obtain ⟨ρ, ρ', sInv, hρ_pos, hρ_le, hρ'_pos, hbiLip, hsInv_eq, hsInv0⟩ :=
    holomorphic_coord_biLipschitz hε₁_pos hsT_diff hsT0 hderiv0
  -- Smooth numerator δ(s) = (log ‖μ s‖)² - (log 2)² vanishing at 0.
  let δ : ℂ → ℝ := fun s => (Real.log ‖μ s‖) ^ 2 - (Real.log 2) ^ 2
  have hδ0 : δ 0 = 0 := by
    simp only [δ]
    rcases hμ0 with h2 | h2
    · rw [h2]; simp
    · rw [h2]; simp
  have hδ_smooth : ContDiffOn ℝ ∞ δ (openDisk ε₀) := by
    have hμ_r : ContDiffOn ℝ ∞ μ (openDisk ε₀) :=
      (hμ.1.contDiffOn isOpen_ball).restrict_scalars ℝ
    have hnormSq : ContDiffOn ℝ ∞ (fun s : ℂ => ‖μ s‖ ^ 2) (openDisk ε₀) := by
      have hre : ContDiffOn ℝ ∞ (fun s => (μ s).re) (openDisk ε₀) :=
        Complex.reCLM.contDiff.comp_contDiffOn hμ_r
      have him : ContDiffOn ℝ ∞ (fun s => (μ s).im) (openDisk ε₀) :=
        Complex.imCLM.contDiff.comp_contDiffOn hμ_r
      have heq : (fun s : ℂ => ‖μ s‖ ^ 2) = fun s => (μ s).re ^ 2 + (μ s).im ^ 2 := by
        funext s
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      rw [heq]
      exact (hre.pow 2).add (him.pow 2)
    have hlog_eq : ∀ s ∈ openDisk ε₀, Real.log ‖μ s‖ = (1 / 2 : ℝ) * Real.log (‖μ s‖ ^ 2) := by
      intro s _
      rw [Real.log_pow]
      ring
    have hlog_s : ContDiffOn ℝ ∞ (fun s => Real.log ‖μ s‖) (openDisk ε₀) := by
      have h1 : ContDiffOn ℝ ∞ (fun s => (1 / 2 : ℝ) * Real.log (‖μ s‖ ^ 2)) (openDisk ε₀) :=
        contDiffOn_const.mul (hnormSq.log fun s hs =>
          pow_ne_zero 2 (norm_ne_zero_iff.mpr (hμ.2 s hs)))
      exact h1.congr hlog_eq
    exact (hlog_s.pow 2).sub contDiffOn_const
  -- δ is Lipschitz on openDisk (ε₀ / 2), hence δ ∘ sInv is Lipschitz on a disk around 0.
  have hδ_c1 : ContDiffOn ℝ 1 δ (openDisk ε₀) := hδ_smooth.of_le (by simp)
  obtain ⟨L_δ, hLδ_pos, hLip_δ⟩ : ∃ L : ℝ, 0 ≤ L ∧
      ∀ s s' : ℂ, s ∈ openDisk (ε₀ / 2) → s' ∈ openDisk (ε₀ / 2) → |δ s - δ s'| ≤ L * ‖s - s'‖ := by
    have hsub : closedBall (0 : ℂ) (ε₀ / 2) ⊆ openDisk ε₀ := closedBall_subset_ball (half_lt_self hε₀)
    have hcont_df : ContinuousOn (fderiv ℝ δ) (closedBall (0 : ℂ) (ε₀ / 2)) := by
      have hc := hδ_c1.continuousOn_fderivWithin isOpen_ball.uniqueDiffOn le_rfl
      refine (hc.mono hsub).congr fun z hz => ?_
      exact (fderivWithin_of_isOpen (s := openDisk ε₀) isOpen_ball (hsub hz)).symm
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) (ε₀ / 2)).exists_bound_of_continuousOn hcont_df
    refine ⟨max M₀ 0, le_max_right _ _, fun s s' hs hs' => ?_⟩
    have hdiff : ∀ z ∈ openDisk (ε₀ / 2), DifferentiableAt ℝ δ z := fun z hz =>
      (hδ_c1.differentiableOn one_ne_zero z (hsub (ball_subset_closedBall hz))).differentiableAt
        (isOpen_ball.mem_nhds (hsub (ball_subset_closedBall hz)))
    have hbd : ∀ z ∈ openDisk (ε₀ / 2), ‖fderiv ℝ δ z‖ ≤ max M₀ 0 := fun z hz =>
      le_trans (hM₀ z (ball_subset_closedBall hz)) (le_max_left _ _)
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbd (convex_ball 0 (ε₀ / 2)) hs' hs
    simpa [Real.norm_eq_abs] using hmv
  -- Choose r_w > 0 so that sInv maps openDisk r_w into openDisk (min ρ (ε₀ / 2)).
  have ha_pos : 0 < ‖deriv sTilde 0‖ := norm_pos_iff.mpr hderiv0
  let K_inv : ℝ := 2 / ‖deriv sTilde 0‖
  have hK_inv_pos : 0 < K_inv := by positivity
  have hsInv_lip : ∀ w w' : ℂ, w ∈ openDisk ρ' → w' ∈ openDisk ρ' →
      ‖sInv w - sInv w'‖ ≤ K_inv * ‖w - w'‖ := by
    intro w w' hw hw'
    have h1 := (hbiLip (sInv w) (sInv w') (hsInv_eq w hw).1 (hsInv_eq w' hw').1).1
    rw [(hsInv_eq w hw).2, (hsInv_eq w' hw').2] at h1
    simp only [K_inv]
    rw [div_mul_eq_mul_div, le_div_iff₀ ha_pos]
    linarith
  let r_w : ℝ := min ρ' ((min ρ (ε₀ / 2)) / K_inv)
  have hr_w_pos : 0 < r_w := lt_min hρ'_pos (div_pos (lt_min hρ_pos (half_pos hε₀)) hK_inv_pos)
  have hLip_δ_comp : ∀ w w' : ℂ, w ∈ openDisk r_w → w' ∈ openDisk r_w →
      |δ (sInv w) - δ (sInv w')| ≤ (L_δ * K_inv) * ‖w - w'‖ := by
    intro w w' hw hw'
    have hw_ρ' : w ∈ openDisk ρ' := openDisk_mono (min_le_left _ _) hw
    have hw'_ρ' : w' ∈ openDisk ρ' := openDisk_mono (min_le_left _ _) hw'
    have hsInv_mem : ∀ z : ℂ, z ∈ openDisk r_w → sInv z ∈ openDisk (ε₀ / 2) := by
      intro z hz
      have hz_ρ' : z ∈ openDisk ρ' := openDisk_mono (min_le_left _ _) hz
      have h1 : ‖sInv z‖ ≤ K_inv * ‖z‖ := by
        simpa [hsInv0] using hsInv_lip z 0 hz_ρ' (zero_mem_openDisk hρ'_pos)
      have hz_lt : ‖z‖ < (min ρ (ε₀ / 2)) / K_inv :=
        lt_of_lt_of_le (mem_openDisk.mp hz) (min_le_right _ _)
      have h2 : K_inv * ‖z‖ < min ρ (ε₀ / 2) := by
        have := (lt_div_iff₀ hK_inv_pos).mp hz_lt
        linarith
      rw [mem_openDisk]
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (min_le_right _ _))
    calc |δ (sInv w) - δ (sInv w')|
        ≤ L_δ * ‖sInv w - sInv w'‖ := hLip_δ _ _ (hsInv_mem w hw) (hsInv_mem w' hw')
      _ ≤ L_δ * (K_inv * ‖w - w'‖) :=
          mul_le_mul_of_nonneg_left (hsInv_lip w w' hw_ρ' hw'_ρ') hLδ_pos
      _ = (L_δ * K_inv) * ‖w - w'‖ := by ring
  -- Apply lipschitz_div_log_of_lipschitz_zero to δ ∘ sInv!
  let R_w : ℂ → ℝ := fun w => if w = 0 then 0 else δ (sInv w) / Real.log (‖w‖⁻¹)
  obtain ⟨r_R, hr_R_pos, hR_lip⟩ :=
    lipschitz_div_log_of_lipschitz_zero hr_w_pos (mul_nonneg hLδ_pos hK_inv_pos.le)
      (by simp [hsInv0, hδ0]) hLip_δ_comp
  have hRw_H : IsHolderNearZero R_w :=
    isHolderNearZero_of_lipschitzOn hr_R_pos (mul_nonneg hLδ_pos hK_inv_pos.le) hR_lip
  -- Define F(w) = c * logHolderModulus ‖w‖ + (m² / n) * R_w w so v agrees with F ∘ sTilde near 0.
  let c : ℝ := (m : ℝ) ^ 2 * (Real.log 2) ^ 2 / (n : ℝ)
  have hc_ne : c ≠ 0 := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    simp only [c]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hm_ne) (pow_ne_zero 2 hlog2_ne)) hn_ne
  let F : ℂ → ℝ := fun w => c * logHolderModulus ‖w‖ + ((m : ℝ) ^ 2 / (n : ℝ)) * R_w w
  have hF_LH : IsLogHolderNearZero F :=
    isLogHolderNearZero_add (isLogHolderNearZero_const_mul_logHolderModulus c)
      (isLogHolderNearZero_of_isHolderNearZero (isHolderNearZero_const_mul hRw_H _))
  have hF_notH0 : ¬ IsHolderAtZero F :=
    not_isHolderAtZero_add_of_right (not_isHolderAtZero_const_mul_logHolderModulus hc_ne)
      (isHolderAtZero_of_isHolderNearZero (isHolderNearZero_const_mul hRw_H _))
  -- Transfer via the normalized coordinate.
  have hcoord := modulus_estimates.2.2 F sTilde ε₁ hε₁_pos hsT_diff hsT0 hderiv0
  have hFsT_LH : IsLogHolderNearZero (F ∘ sTilde) := hcoord.1.mp hF_LH
  have hFsT_notH0 : ¬ IsHolderAtZero (F ∘ sTilde) := fun h => hF_notH0 (hcoord.2.1.mpr h)
  -- Show v agrees with F ∘ sTilde on a small disk openDisk r_eq.
  have hsT_cont0 : ContinuousAt sTilde 0 :=
    hsT_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (zero_mem_openDisk hε₁_pos))
  have hpre : sTilde ⁻¹' openDisk (min ρ' 1) ∈ 𝓝 (0 : ℂ) :=
    hsT_cont0.preimage_mem_nhds
      (by rw [hsT0]; exact isOpen_ball.mem_nhds (zero_mem_openDisk (lt_min hρ'_pos one_pos)))
  obtain ⟨r_s, hr_s_pos, hr_s_sub⟩ := Metric.mem_nhds_iff.mp hpre
  let r_eq : ℝ := min ρ r_s
  have hr_eq_pos : 0 < r_eq := lt_min hρ_pos hr_s_pos
  have hv_eq : ∀ s ∈ openDisk r_eq, (F ∘ sTilde) s = v s := by
    intro s hs
    have hs_ρ : s ∈ openDisk ρ := openDisk_mono (min_le_left _ _) hs
    have hs_ε₁ : s ∈ openDisk ε₁ := openDisk_mono hρ_le hs_ρ
    have hsT_mem : sTilde s ∈ openDisk (min ρ' 1) := hr_s_sub (openDisk_mono (min_le_right _ _) hs)
    have hsT_ρ' : sTilde s ∈ openDisk ρ' := openDisk_mono (min_le_left _ _) hsT_mem
    have hsT_lt1 : ‖sTilde s‖ < 1 := lt_of_lt_of_le (mem_openDisk.mp hsT_mem) (min_le_right _ _)
    -- sInv (sTilde s) = s by injectivity of sTilde on openDisk ρ
    have hsInv_sT : sInv (sTilde s) = s := by
      have h1 := (hbiLip (sInv (sTilde s)) s (hsInv_eq (sTilde s) hsT_ρ').1 hs_ρ).1
      rw [(hsInv_eq (sTilde s) hsT_ρ').2, sub_self, norm_zero] at h1
      have hnorm0 : ‖sInv (sTilde s) - s‖ = 0 :=
        le_antisymm (by nlinarith [norm_nonneg (sInv (sTilde s) - s)]) (norm_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    by_cases hs0 : s = 0
    · subst hs0
      simp [Function.comp_apply, F, R_w, hsT0, logHolderModulus_zero, v]
    · have hsT_ne : sTilde s ≠ 0 := by
        intro h0
        have := hsInv_sT
        rw [h0, hsInv0] at this
        exact hs0 this.symm
      have hsT_pos : 0 < ‖sTilde s‖ := norm_pos_iff.mpr hsT_ne
      have hq_norm : ‖q s‖ = ‖sTilde s‖ ^ n := by
        simp only [q, ← hsT_pow s hs_ε₁, norm_pow]
      have hlog_q : Real.log (‖q s‖⁻¹) = (n : ℝ) * Real.log (‖sTilde s‖⁻¹) := by
        rw [hq_norm, ← inv_pow, Real.log_pow]
      simp only [Function.comp_apply, F, R_w, hsT_ne, ↓reduceIte, hsInv_sT,
        logHolderModulus_of_mem hsT_pos hsT_lt1, v, c, δ]
      rw [dynamicalPotentialV_ne_zero m μ (fun z => z ^ n * ψ z) hs0,
        show Real.log (‖s ^ n * ψ s‖⁻¹) = (n : ℝ) * Real.log (‖sTilde s‖⁻¹) from hlog_q]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hlog_ne : Real.log (‖sTilde s‖⁻¹) ≠ 0 :=
        ne_of_gt (Real.log_pos ((one_lt_inv₀ hsT_pos).mpr hsT_lt1))
      field_simp [hn_ne, hlog_ne]
      ring
  have hv_LH : IsLogHolderNearZero v := isLogHolderNearZero_congr_on hr_eq_pos hv_eq hFsT_LH
  have hv_notH0 : ¬ IsHolderAtZero v := fun h =>
    hFsT_notH0 (isHolderAtZero_congr_on hr_eq_pos (fun s hs => (hv_eq s hs).symm) h)
  exact ⟨hv_LH, hv_notH0, not_isHolderNearZero_of_not_isHolderAtZero hv_notH0⟩

end LocalNthRootAndPotential

/-! ## General `1 ≤ n`, `1 ≤ m` Dynamical Non-Hölder Theorem -/

/-- General dynamical non-Hölder potential and pairing theorem for `q(s) = s ^ n * ψ s`
(`1 ≤ n`, `1 ≤ m`, `μ 0 ∈ {2, 2⁻¹}`). -/
theorem dynamical_nonHolder_general {n m : ℕ} {ε₀ M_u : ℝ} {μ ψ : ℂ → ℂ} {b u I_f : ℂ → ℝ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hε₀ : 0 < ε₀)
    (hμ : IsHolomorphicUnitOn (openDisk ε₀) μ) (hψ : IsHolomorphicUnitOn (openDisk ε₀) ψ)
    (hμ0 : μ 0 = 2 ∨ μ 0 = (2 : ℂ)⁻¹)
    (hq_bd : ∀ s ∈ puncturedDisk ε₀, 0 < ‖s ^ n * ψ s‖ ∧ ‖s ^ n * ψ s‖ < 1)
    (hb : ContDiffOn ℝ ∞ b (openDisk ε₀))
    (hu_bd : ∀ s ∈ puncturedDisk ε₀, |u s| ≤ M_u)
    (hharm : HarmonicOnNhd
      (fun s : ℂ => (1 / 2 : ℝ) * (b s + u s) - dynamicalPotentialV m μ (fun z => z ^ n * ψ z) s)
      (puncturedDisk ε₀))
    (hIf : IsHolderNearZero I_f) :
    let q : ℂ → ℂ := fun z => z ^ n * ψ z
    let v : ℂ → ℝ := dynamicalPotentialV m μ q
    ∃ (ε₁ : ℝ) (h₀ : ℂ → ℝ),
      0 < ε₁ ∧ ε₁ ≤ ε₀ ∧ HarmonicOnNhd h₀ (openDisk ε₁) ∧ ContDiffOn ℝ ∞ h₀ (openDisk ε₁) ∧
      (∀ s ∈ puncturedDisk ε₁, (1 / 2 : ℝ) * (b s + u s) = h₀ s + v s) ∧
      (∀ s ∈ puncturedDisk ε₁, u s = (2 * h₀ s - b s) + 2 * v s) ∧
      IsLogHolderNearZero (fun s => h₀ s + v s) ∧ ¬ IsHolderAtZero (fun s => h₀ s + v s) ∧
      ¬ IsHolderNearZero (fun s => h₀ s + v s) ∧
      (let uExt : ℂ → ℝ := fun s => (2 * h₀ s - b s) + 2 * v s
       ContinuousOn uExt (openDisk ε₁) ∧ (∀ s ∈ puncturedDisk ε₁, uExt s = u s) ∧
       IsLogHolderNearZero uExt ∧ ¬ IsHolderAtZero uExt ∧ ¬ IsHolderNearZero uExt) ∧
      (let pairingExt : ℂ → ℝ := fun s => ((2 * h₀ s - b s) + 2 * v s) - I_f s
       IsLogHolderNearZero pairingExt ∧ ¬ IsHolderAtZero pairingExt ∧
       ¬ IsHolderNearZero pairingExt) := by
  intro q v
  have hv_cont : ContinuousOn v (openDisk ε₀) :=
    continuousOn_dynamicalPotentialV hn hε₀ hμ hψ hq_bd
  obtain ⟨hv_LH, hv_notH0, _⟩ := dynamicalPotentialV_regularity hn hm hε₀ hμ hψ hμ0
  -- Shrink to ε₁ = ε₀ / 2 so b and v are bounded on closedBall 0 ε₁ ⊆ openDisk ε₀.
  let ε₁ : ℝ := ε₀ / 2
  have hε₁_pos : 0 < ε₁ := half_pos hε₀
  have hε₁_le : ε₁ ≤ ε₀ := half_le_self hε₀.le
  have hcb_sub : closedBall (0 : ℂ) ε₁ ⊆ openDisk ε₀ := closedBall_subset_ball (half_lt_self hε₀)
  obtain ⟨M_b, hM_b⟩ := (isCompact_closedBall (0 : ℂ) ε₁).exists_bound_of_continuousOn
    (hb.continuousOn.mono hcb_sub)
  obtain ⟨M_v, hM_v⟩ := (isCompact_closedBall (0 : ℂ) ε₁).exists_bound_of_continuousOn
    (hv_cont.mono hcb_sub)
  let h_diff : ℂ → ℝ := fun s => (1 / 2 : ℝ) * (b s + u s) - v s
  have hh_harm : HarmonicOnNhd h_diff (puncturedDisk ε₁) :=
    hharm.mono (puncturedDisk_mono hε₁_le)
  have hh_bd : ∀ s ∈ puncturedDisk ε₁, |h_diff s| ≤ (1 / 2 : ℝ) * (max M_b 0 + max M_u 0) + max M_v 0 := by
    intro s hs
    have hs_cb : s ∈ closedBall (0 : ℂ) ε₁ := ball_subset_closedBall hs.1
    have hs_ε₀ : s ∈ puncturedDisk ε₀ := puncturedDisk_mono hε₁_le hs
    have hb_le : |b s| ≤ max M_b 0 := le_trans (by simpa [Real.norm_eq_abs] using hM_b s hs_cb) (le_max_left _ _)
    have hu_le : |u s| ≤ max M_u 0 := le_trans (hu_bd s hs_ε₀) (le_max_left _ _)
    have hv_le : |v s| ≤ max M_v 0 := le_trans (by simpa [Real.norm_eq_abs] using hM_v s hs_cb) (le_max_left _ _)
    calc |(1 / 2 : ℝ) * (b s + u s) - v s|
        ≤ |(1 / 2 : ℝ) * (b s + u s)| + |v s| := abs_sub _ _
      _ = (1 / 2 : ℝ) * |b s + u s| + |v s| := by rw [abs_mul, abs_of_pos (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * (|b s| + |u s|) + |v s| := by gcongr; exact abs_add_le _ _
      _ ≤ (1 / 2 : ℝ) * (max M_b 0 + max M_u 0) + max M_v 0 := by linarith
  -- Apply 2D bounded harmonic removable singularity!
  obtain ⟨h₀, hh₀_harm, hh₀_smooth, hh₀_eq, _⟩ :=
    harmonic_removable_singularity hε₁_pos hh_harm hh_bd
  -- Regularity of smooth pieces h₀ and b.
  have hh₀_H : IsHolderNearZero h₀ := isHolderNearZero_of_contDiffOn hε₁_pos (hh₀_smooth.of_le (by simp))
  have hb_H : IsHolderNearZero b := isHolderNearZero_of_contDiffOn hε₀ (hb.of_le (by simp))
  have h2h0b_H : IsHolderNearZero (fun s => 2 * h₀ s - b s) :=
    isHolderNearZero_sub (isHolderNearZero_const_mul hh₀_H 2) hb_H
  have h2v_LH : IsLogHolderNearZero (fun s => 2 * v s) := isLogHolderNearZero_const_mul hv_LH 2
  have h2v_notH0 : ¬ IsHolderAtZero (fun s => 2 * v s) := by
    intro h2v
    apply hv_notH0
    change IsHolderAtZero v
    have h1 : (fun s => (1 / 2 : ℝ) * (2 * v s)) = v := by ext s; ring
    rw [← h1]
    exact isHolderAtZero_const_mul h2v (1 / 2)
  have huExt_LH : IsLogHolderNearZero (fun s => (2 * h₀ s - b s) + 2 * v s) :=
    isLogHolderNearZero_add (isLogHolderNearZero_of_isHolderNearZero h2h0b_H) h2v_LH
  have huExt_notH0 : ¬ IsHolderAtZero (fun s => (2 * h₀ s - b s) + 2 * v s) :=
    not_isHolderAtZero_add_of_left (isHolderAtZero_of_isHolderNearZero h2h0b_H) h2v_notH0
  have hpair_LH : IsLogHolderNearZero (fun s => ((2 * h₀ s - b s) + 2 * v s) - I_f s) :=
    isLogHolderNearZero_sub huExt_LH (isLogHolderNearZero_of_isHolderNearZero hIf)
  have hpair_notH0 : ¬ IsHolderAtZero (fun s => ((2 * h₀ s - b s) + 2 * v s) - I_f s) :=
    not_isHolderAtZero_sub_of_right huExt_notH0 (isHolderAtZero_of_isHolderNearZero hIf)
  refine ⟨ε₁, h₀, hε₁_pos, hε₁_le, hh₀_harm, hh₀_smooth, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have := hh₀_eq s hs
    simp only [h_diff] at this
    linarith
  · intro s hs
    have := hh₀_eq s hs
    simp only [h_diff] at this
    linarith
  · exact isLogHolderNearZero_add (isLogHolderNearZero_of_isHolderNearZero hh₀_H) hv_LH
  · exact not_isHolderAtZero_add_of_left (isHolderAtZero_of_isHolderNearZero hh₀_H) hv_notH0
  · exact not_isHolderNearZero_of_not_isHolderAtZero
      (not_isHolderAtZero_add_of_left (isHolderAtZero_of_isHolderNearZero hh₀_H) hv_notH0)
  · refine ⟨?_, ?_, huExt_LH, huExt_notH0, not_isHolderNearZero_of_not_isHolderAtZero huExt_notH0⟩
    · exact ((continuousOn_const.mul hh₀_smooth.continuousOn).sub
        (hb.continuousOn.mono (openDisk_mono hε₁_le))).add
        (continuousOn_const.mul (hv_cont.mono (openDisk_mono hε₁_le)))
    · intro s hs
      have := hh₀_eq s hs
      simp only [h_diff] at this
      linarith
  · exact ⟨hpair_LH, hpair_notH0, not_isHolderNearZero_of_not_isHolderAtZero hpair_notH0⟩

/-- Explicit unconditional witness of the dynamical non-Hölder hypotheses for any `1 ≤ n` and `1 ≤ m`. -/
private lemma dynamical_witness_general (n m : ℕ) (hn : 1 ≤ n) :
    let ε₀ : ℝ := 1 / 2
    let μ : ℂ → ℂ := fun _ => 2
    let ψ : ℂ → ℂ := fun _ => 1
    let b : ℂ → ℝ := fun _ => 0
    let u : ℂ → ℝ := fun s => 2 * dynamicalPotentialV m μ (fun z => z ^ n * ψ z) s
    let I_f : ℂ → ℝ := fun _ => 0
    let M_u : ℝ := 2 * (m : ℝ) ^ 2 * Real.log 2
    0 < ε₀ ∧
    IsHolomorphicUnitOn (openDisk ε₀) μ ∧ IsHolomorphicUnitOn (openDisk ε₀) ψ ∧
    (μ 0 = 2 ∨ μ 0 = (2 : ℂ)⁻¹) ∧
    (∀ s ∈ puncturedDisk ε₀, 0 < ‖s ^ n * ψ s‖ ∧ ‖s ^ n * ψ s‖ < 1) ∧
    ContDiffOn ℝ ∞ b (openDisk ε₀) ∧
    (∀ s ∈ puncturedDisk ε₀, |u s| ≤ M_u) ∧
    HarmonicOnNhd
      (fun s : ℂ => (1 / 2 : ℝ) * (b s + u s) - dynamicalPotentialV m μ (fun z => z ^ n * ψ z) s)
      (puncturedDisk ε₀) ∧
    IsHolderNearZero I_f := by
  refine ⟨by norm_num, ⟨differentiableOn_const _, fun _ _ => by norm_num⟩,
    ⟨differentiableOn_const _, fun _ _ => one_ne_zero⟩, Or.inl rfl, ?_, contDiffOn_const, ?_, ?_,
    isHolderNearZero_const 0⟩
  · intro s hs
    have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs.2
    have hs_lt : ‖s‖ < 1 / 2 := (mem_puncturedDisk.mp hs).1
    simp only [mul_one, norm_pow]
    refine ⟨pow_pos hs_pos n, ?_⟩
    have hlt1 : ‖s‖ < 1 := by linarith
    exact pow_lt_one₀ hs_pos.le hlt1 (by omega)
  · intro s hs
    have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs.2
    have hs_lt : ‖s‖ < 1 / 2 := (mem_puncturedDisk.mp hs).1
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_ge : Real.log 2 ≤ Real.log (‖s ^ n * (1 : ℂ)‖⁻¹) := by
      simp only [mul_one, norm_pow, ← inv_pow, Real.log_pow]
      have h2_le : (2 : ℝ) ≤ ‖s‖⁻¹ := by
        rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 2) hs_pos]
        linarith
      have hlog_s : Real.log 2 ≤ Real.log (‖s‖⁻¹) := Real.log_le_log (by norm_num) h2_le
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      calc Real.log 2 = 1 * Real.log 2 := (one_mul _).symm
        _ ≤ (n : ℝ) * Real.log (‖s‖⁻¹) := mul_le_mul hn_ge1 hlog_s hlog2.le (by positivity)
    have hlog_pos : 0 < Real.log (‖s ^ n * (1 : ℂ)‖⁻¹) := lt_of_lt_of_le hlog2 hlog_ge
    dsimp only
    rw [dynamicalPotentialV_ne_zero m _ _ hs.2]
    simp only [Complex.norm_ofNat]
    rw [abs_of_nonneg (by positivity)]
    calc 2 * ((m : ℝ) ^ 2 * Real.log 2 ^ 2 / Real.log (‖s ^ n * (1 : ℂ)‖⁻¹))
        ≤ 2 * ((m : ℝ) ^ 2 * Real.log 2 ^ 2 / Real.log 2) := by gcongr
      _ = 2 * (m : ℝ) ^ 2 * Real.log 2 := by
          field_simp [ne_of_gt hlog2]
  · have hzero :
        (fun s : ℂ =>
          (1 / 2 : ℝ) * ((0 : ℝ) + 2 * dynamicalPotentialV m (fun _ => 2) (fun z => z ^ n * 1) s) -
            dynamicalPotentialV m (fun _ => 2) (fun z => z ^ n * 1) s) = fun _ => 0 := by
      funext s; ring
    rw [hzero]
    exact harmonicOnNhd_const 0

/-! ## Proposition C.1 (`n = 2`) and Remark C.2 (`n = 1`) Exports -/

/-- Exact proof of `ArchimedeanHeightPairing.NonHolder.Core.PropNonHolderDynamicalProp` (Proposition C.1, `n = 2`). -/
theorem propNonHolderDynamical_proof : PropNonHolderDynamicalProp := by
  refine ⟨?_, ?_, ?_⟩
  · intro ε₀ m μ ψ b u I_f M_u hε₀ hm _hEven hμ hψ hμ0 hq_bd hb hu_bd hharm hIf
    exact dynamical_nonHolder_general (n := 2) (by decide) (by omega) hε₀ hμ hψ hμ0 hq_bd hb
      hu_bd hharm hIf
  · intro int_C i
    exact sub_self (int_C i)
  · have hw := dynamical_witness_general 2 2 (by decide)
    exact ⟨1 / 2, 2, fun _ => 2, fun _ => 1, fun _ => 0,
      fun s => 2 * dynamicalPotentialV 2 (fun _ => 2) (fun z => z ^ 2 * 1) s,
      fun _ => 0, 2 * (2 : ℝ) ^ 2 * Real.log 2,
      hw.1, le_rfl, even_two, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
      hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2⟩

/-- Dynamical non-Hölder potential & height pairing theorem for Remark C.2's irreducible `I_1`
elliptic K3 surface (`q(s) = s * ψ s`, `1 ≤ m`), together with an unconditional witness. -/
def RemarkC2DynamicalNonHolderProp : Prop :=
  (∀ (ε₀ : ℝ) (m : ℕ) (μ ψ : ℂ → ℂ) (b u I_f : ℂ → ℝ) (M_u : ℝ),
    0 < ε₀ → 1 ≤ m →
    IsHolomorphicUnitOn (openDisk ε₀) μ → IsHolomorphicUnitOn (openDisk ε₀) ψ →
    (μ 0 = 2 ∨ μ 0 = (2 : ℂ)⁻¹) →
    (∀ s ∈ puncturedDisk ε₀, 0 < ‖s * ψ s‖ ∧ ‖s * ψ s‖ < 1) →
    ContDiffOn ℝ ∞ b (openDisk ε₀) → (∀ s ∈ puncturedDisk ε₀, |u s| ≤ M_u) →
    HarmonicOnNhd
      (fun s : ℂ => (1 / 2 : ℝ) * (b s + u s) - dynamicalPotentialV m μ (fun z => z * ψ z) s)
      (puncturedDisk ε₀) →
    IsHolderNearZero I_f →
      let q : ℂ → ℂ := fun z => z * ψ z; let v : ℂ → ℝ := dynamicalPotentialV m μ q
      ∃ (ε₁ : ℝ) (h₀ : ℂ → ℝ),
        0 < ε₁ ∧ ε₁ ≤ ε₀ ∧ HarmonicOnNhd h₀ (openDisk ε₁) ∧ ContDiffOn ℝ ∞ h₀ (openDisk ε₁) ∧
        (∀ s ∈ puncturedDisk ε₁, (1 / 2 : ℝ) * (b s + u s) = h₀ s + v s) ∧
        (∀ s ∈ puncturedDisk ε₁, u s = (2 * h₀ s - b s) + 2 * v s) ∧
        IsLogHolderNearZero (fun s => h₀ s + v s) ∧ ¬ IsHolderAtZero (fun s => h₀ s + v s) ∧
        ¬ IsHolderNearZero (fun s => h₀ s + v s) ∧
        (let uExt : ℂ → ℝ := fun s => (2 * h₀ s - b s) + 2 * v s
         ContinuousOn uExt (openDisk ε₁) ∧ (∀ s ∈ puncturedDisk ε₁, uExt s = u s) ∧
         IsLogHolderNearZero uExt ∧ ¬ IsHolderAtZero uExt ∧ ¬ IsHolderNearZero uExt) ∧
        (let pairingExt : ℂ → ℝ := fun s => ((2 * h₀ s - b s) + 2 * v s) - I_f s
         IsLogHolderNearZero pairingExt ∧ ¬ IsHolderAtZero pairingExt ∧
         ¬ IsHolderNearZero pairingExt)) ∧
  (∃ (ε₀ : ℝ) (m : ℕ) (μ ψ : ℂ → ℂ) (b u I_f : ℂ → ℝ) (M_u : ℝ),
    0 < ε₀ ∧ 1 ≤ m ∧
    IsHolomorphicUnitOn (openDisk ε₀) μ ∧ IsHolomorphicUnitOn (openDisk ε₀) ψ ∧
    (μ 0 = 2 ∨ μ 0 = (2 : ℂ)⁻¹) ∧
    (∀ s ∈ puncturedDisk ε₀, 0 < ‖s * ψ s‖ ∧ ‖s * ψ s‖ < 1) ∧
    ContDiffOn ℝ ∞ b (openDisk ε₀) ∧ (∀ s ∈ puncturedDisk ε₀, |u s| ≤ M_u) ∧
    HarmonicOnNhd
      (fun s : ℂ => (1 / 2 : ℝ) * (b s + u s) - dynamicalPotentialV m μ (fun z => z * ψ z) s)
      (puncturedDisk ε₀) ∧
    IsHolderNearZero I_f)

/-- Proof of `RemarkC2DynamicalNonHolderProp` (specialization of `dynamical_nonHolder_general` to `n = 1`). -/
theorem remarkC2DynamicalNonHolder_proof : RemarkC2DynamicalNonHolderProp := by
  refine ⟨?_, ?_⟩
  · intro ε₀ m μ ψ b u I_f M_u hε₀ hm hμ hψ hμ0 hq_bd hb hu_bd hharm hIf
    have hq_bd1 : ∀ s ∈ puncturedDisk ε₀, 0 < ‖s ^ 1 * ψ s‖ ∧ ‖s ^ 1 * ψ s‖ < 1 := by
      simpa [pow_one] using hq_bd
    have hharm1 : HarmonicOnNhd
        (fun s : ℂ => (1 / 2 : ℝ) * (b s + u s) - dynamicalPotentialV m μ (fun z => z ^ 1 * ψ z) s)
        (puncturedDisk ε₀) := by
      simpa [pow_one] using hharm
    simpa [pow_one] using
      dynamical_nonHolder_general (n := 1) le_rfl hm hε₀ hμ hψ hμ0 hq_bd1 hb hu_bd hharm1 hIf
  · have hw := dynamical_witness_general 1 1 le_rfl
    refine ⟨1 / 2, 1, fun _ => 2, fun _ => 1, fun _ => 0,
      fun s => 2 * dynamicalPotentialV 1 (fun _ => 2) (fun z => z * 1) s,
      fun _ => 0, 2 * (1 : ℝ) ^ 2 * Real.log 2,
      hw.1, le_rfl, hw.2.1, hw.2.2.1, hw.2.2.2.1, ?_, hw.2.2.2.2.2.1, ?_, ?_,
      hw.2.2.2.2.2.2.2.2⟩
    · simpa only [pow_one] using hw.2.2.2.2.1
    · simpa only [pow_one, Nat.cast_one] using hw.2.2.2.2.2.2.1
    · simpa only [pow_one] using hw.2.2.2.2.2.2.2.1

end ArchimedeanHeightPairing.NonHolder.AppendixC
