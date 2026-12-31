module

public import ArchimedeanHeightPairing.NonHolder.Core
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

@[expose] public section
noncomputable section

/-!
# Residue and period normalization at a node
-/

set_option autoImplicit false

namespace ArchimedeanHeightPairing.NonHolder.AppendixB

open ArchimedeanHeightPairing.NonHolder.Core
open Complex MeasureTheory Set Filter Metric
open scoped Real Topology

def NodalPeriodNormalizationStepProp : Prop :=
  ∀ (r₀ r₁ : ℝ) (h : ℂ × ℂ → ℂ),
    0 < r₁ → r₁ < r₀ → DifferentiableOn ℂ h (openDisk r₀ ×ˢ openDisk r₀) → h (0, 0) ≠ 0 →
      let p : ℂ → ℂ := fun s =>
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          circleIntegral (fun z₁ : ℂ => -h (z₁, s / z₁) / z₁) 0 r₁
      DifferentiableOn ℂ p (openDisk (r₀ * r₁)) ∧ p 0 = -h (0, 0) ∧ p 0 ≠ 0 ∧
        ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ r₀ * r₁ ∧ IsHolomorphicUnitOn (openDisk ε₁) p ∧
          (∀ s ∈ openDisk ε₁,
            circleIntegral (fun z₁ : ℂ => -h (z₁, s / z₁) / (p s * z₁)) 0 r₁ =
              2 * (Real.pi : ℂ) * Complex.I) ∧
          Tendsto (fun z₁ : ℂ => z₁ * (-h (z₁, 0) / (p 0 * z₁))) (𝓝[≠] (0 : ℂ)) (𝓝 (1 : ℂ))

private lemma two_pi_I_ne_zero' : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

/-- Centered Cauchy integral formula for the first derivative at the center `w`. -/
private lemma deriv_eq_centered_circleIntegral {f : ℂ → ℂ} {w : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hf : DifferentiableOn ℂ f (Metric.closedBall w δ)) :
    deriv f w = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      circleIntegral (fun u : ℂ => u ^ (-2 : ℤ) • f (w + u)) 0 δ := by
  have hdiff_cl : DiffContOnCl ℂ f (Metric.ball w δ) := by
    refine ⟨hf.mono Metric.ball_subset_closedBall, ?_⟩
    rw [closure_ball w hδ.ne']
    exact hf.continuousOn
  have hci : CircleIntegrable f w δ :=
    (hf.continuousOn.mono Metric.sphere_subset_closedBall).circleIntegrable hδ.le
  have hw_not_sph : w ∉ Metric.sphere w |δ| := by
    rw [abs_of_pos hδ, Metric.mem_sphere, dist_self]
    exact hδ.ne
  have hderiv_int :
      HasDerivAt (fun u : ℂ => circleIntegral (fun z : ℂ => (z - u)⁻¹ • f z) w δ)
        (circleIntegral (fun z : ℂ => (z - w) ^ (-2 : ℤ) • f z) w δ) w :=
    Complex.hasDerivAt_circleIntegral_sub_inv_smul hci hw_not_sph
  have hEq :
      (fun u : ℂ => circleIntegral (fun z : ℂ => (z - u)⁻¹ • f z) w δ) =ᶠ[𝓝 w]
        (fun u : ℂ => (2 * (Real.pi : ℂ) * Complex.I) • f u) := by
    filter_upwards [Metric.ball_mem_nhds w hδ] with u hu
    exact hdiff_cl.circleIntegral_sub_inv_smul hu
  have hderiv_scaled :
      HasDerivAt (fun u : ℂ => (2 * (Real.pi : ℂ) * Complex.I) * f u)
        (circleIntegral (fun z : ℂ => (z - w) ^ (-2 : ℤ) • f z) w δ) w := by
    simpa [smul_eq_mul] using hderiv_int.congr_of_eventuallyEq hEq.symm
  have hderiv_f :
      HasDerivAt f ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        circleIntegral (fun z : ℂ => (z - w) ^ (-2 : ℤ) • f z) w δ) w := by
    have hmul := hderiv_scaled.const_mul (2 * (Real.pi : ℂ) * Complex.I)⁻¹
    have hfun : (fun y : ℂ => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((2 * (Real.pi : ℂ) * Complex.I) * f y)) = f := by
      funext y
      rw [← mul_assoc, inv_mul_cancel₀ two_pi_I_ne_zero', one_mul]
    rwa [hfun] at hmul
  rw [hderiv_f.deriv]
  congr 1
  -- Shift circle center from `w` to `0`
  unfold circleIntegral
  congr 1
  funext θ
  have hcm : circleMap w δ θ = w + circleMap 0 δ θ := by
    simp [circleMap]
  have hdcm : deriv (circleMap w δ) θ = deriv (circleMap 0 δ) θ := by
    simp [deriv_circleMap]
  rw [hdcm, hcm]
  dsimp only
  rw [add_sub_cancel_left]

/-- Cauchy derivative estimate `‖deriv f w‖ ≤ M / δ` when `‖f‖ ≤ M` on `sphere w δ`. -/
private lemma norm_deriv_le_of_norm_le_sphere {f : ℂ → ℂ} {w : ℂ} {δ M : ℝ}
    (hδ : 0 < δ)
    (hf : DifferentiableOn ℂ f (Metric.closedBall w δ))
    (hbound : ∀ z ∈ Metric.sphere w δ, ‖f z‖ ≤ M) :
    ‖deriv f w‖ ≤ M / δ := by
  rw [deriv_eq_centered_circleIntegral hδ hf, norm_mul, norm_inv]
  have hnorm_2piI : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  rw [hnorm_2piI]
  have hint_le :
      ‖circleIntegral (fun u : ℂ => u ^ (-2 : ℤ) • f (w + u)) 0 δ‖ ≤
        2 * Real.pi * δ * (M / δ ^ 2) := by
    have hle := circleIntegral.norm_integral_le_of_norm_le_const (c := (0 : ℂ)) (R := δ)
      (C := M / δ ^ 2) (f := fun u : ℂ => u ^ (-2 : ℤ) • f (w + u)) hδ.le ?_
    · simpa [mul_comm, mul_left_comm, mul_assoc] using hle
    · intro u hu
      have hu_norm : ‖u‖ = δ := by
        simpa [Metric.mem_sphere, dist_zero_right, abs_of_pos hδ] using hu
      have hwu_sph : w + u ∈ Metric.sphere w δ := by
        rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, hu_norm]
      rw [smul_eq_mul, norm_mul, norm_zpow, hu_norm]
      have hpow : δ ^ (-2 : ℤ) = (δ ^ 2)⁻¹ := by
        rw [zpow_neg, zpow_ofNat]
      rw [hpow, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (hbound (w + u) hwu_sph) (sq_nonneg δ)
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  calc
    (2 * Real.pi)⁻¹ * ‖circleIntegral (fun u : ℂ => u ^ (-2 : ℤ) • f (w + u)) 0 δ‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * δ * (M / δ ^ 2)) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hpi_pos.le)
    _ = M / δ := by field_simp [hpi_pos.ne', hδ.ne']

/-- **Lemma B.1 Proof Step (a)** (corrected residue `+1`): holomorphicity, evaluation at `0`,
unit neighborhood, period normalization `2π i`, and simple-pole residue `1`. -/
theorem nodalPeriodNormalizationStep_proof :
    NodalPeriodNormalizationStepProp := by
  intro r₀ r₁ h hr₁_pos hr₁_lt hh hh0
  set p : ℂ → ℂ := fun s =>
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      circleIntegral (fun z₁ : ℂ => -h (z₁, s / z₁) / z₁) 0 r₁
  have hr₀_pos : 0 < r₀ := lt_trans hr₁_pos hr₁_lt
  have hprod_open : IsOpen (openDisk r₀ ×ˢ openDisk r₀) :=
    Metric.isOpen_ball.prod Metric.isOpen_ball
  -- Rewrite p(s) as -(2π)⁻¹ * ∫_0^{2π} h(circleMap 0 r₁ θ, s / circleMap 0 r₁ θ) dθ
  have hp_rew : ∀ s : ℂ,
      p s = -(2 * (Real.pi : ℂ))⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), h (circleMap 0 r₁ θ, s / circleMap 0 r₁ θ) := by
    intro s
    dsimp only [p]
    unfold circleIntegral
    have hint_eq :
        (fun θ : ℝ => deriv (circleMap 0 r₁) θ •
            (-h (circleMap 0 r₁ θ, s / circleMap 0 r₁ θ) / circleMap 0 r₁ θ)) =
          (fun θ : ℝ => (-Complex.I) * h (circleMap 0 r₁ θ, s / circleMap 0 r₁ θ)) := by
      funext θ
      have hne : circleMap 0 r₁ θ ≠ 0 := circleMap_ne_center hr₁_pos.ne'
      rw [deriv_circleMap, smul_eq_mul]
      field_simp [hne]
    rw [hint_eq, intervalIntegral.integral_const_mul, ← mul_assoc]
    congr 1
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp [hpi, Complex.I_ne_zero]
  -- 1. Differentiability of p on openDisk (r₀ * r₁)
  have hp_diff : DifferentiableOn ℂ p (openDisk (r₀ * r₁)) := by
    intro s₀ hs₀
    rw [mem_openDisk] at hs₀
    set ρ : ℝ := (r₀ * r₁ - ‖s₀‖) / 3
    have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
    set δ : ℝ := ρ / r₁
    have hδ_pos : 0 < δ := div_pos hρ_pos hr₁_pos
    have hbound_rad : (‖s₀‖ + ρ) / r₁ + δ < r₀ := by
      dsimp only [δ, ρ]
      rw [← add_div, div_lt_iff₀ hr₁_pos]
      linarith
    set R₂ : ℝ := (‖s₀‖ + ρ) / r₁ + δ
    have hR₂_lt : R₂ < r₀ := hbound_rad
    -- Bound ‖h‖ on compact sphere 0 r₁ × closedBall 0 R₂
    have hK_comp : IsCompact (Metric.sphere (0 : ℂ) r₁ ×ˢ Metric.closedBall (0 : ℂ) R₂) :=
      (isCompact_sphere (0 : ℂ) r₁).prod (isCompact_closedBall (0 : ℂ) R₂)
    have hK_sub : Metric.sphere (0 : ℂ) r₁ ×ˢ Metric.closedBall (0 : ℂ) R₂ ⊆
        openDisk r₀ ×ˢ openDisk r₀ := by
      rintro ⟨z₁, z₂⟩ ⟨hz₁, hz₂⟩
      rw [Metric.mem_sphere, dist_zero_right] at hz₁
      rw [Metric.mem_closedBall, dist_zero_right] at hz₂
      exact ⟨by rw [mem_openDisk, hz₁]; exact hr₁_lt,
        by rw [mem_openDisk]; exact lt_of_le_of_lt hz₂ hR₂_lt⟩
    obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn (hh.continuousOn.mono hK_sub)
    set M : ℝ := max M₀ 0
    have hM_bound : ∀ z₁ ∈ Metric.sphere (0 : ℂ) r₁, ∀ z₂ ∈ Metric.closedBall (0 : ℂ) R₂,
        ‖h (z₁, z₂)‖ ≤ M := fun z₁ hz₁ z₂ hz₂ =>
      (hM₀ (z₁, z₂) ⟨hz₁, hz₂⟩).trans (le_max_left _ _)
    -- Apply dominated differentiation under the interval integral
    let F : ℂ → ℝ → ℂ := fun s θ => h (circleMap 0 r₁ θ, s / circleMap 0 r₁ θ)
    let F' : ℂ → ℝ → ℂ := fun s θ =>
      deriv (fun u : ℂ => h (circleMap 0 r₁ θ, u)) (s / circleMap 0 r₁ θ) / circleMap 0 r₁ θ
    have hmem_ball : ∀ s ∈ Metric.ball s₀ ρ, ∀ θ : ℝ,
        Metric.closedBall (s / circleMap 0 r₁ θ) δ ⊆ Metric.closedBall (0 : ℂ) R₂ := by
      intro s hs θ u hu
      rw [Metric.mem_closedBall, dist_zero_right]
      have hcm_norm : ‖circleMap 0 r₁ θ‖ = r₁ := by
        simp [abs_of_pos hr₁_pos]
      have hs_norm : ‖s‖ < ‖s₀‖ + ρ := by
        have h1 : ‖s - s₀‖ < ρ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
        have h2 : ‖s‖ ≤ ‖s₀‖ + ‖s - s₀‖ := norm_le_insert' s s₀
        linarith
      have hdiv_norm : ‖s / circleMap 0 r₁ θ‖ < (‖s₀‖ + ρ) / r₁ := by
        rw [norm_div, hcm_norm]
        exact div_lt_div_of_pos_right hs_norm hr₁_pos
      have hu_dist : ‖u - s / circleMap 0 r₁ θ‖ ≤ δ := by
        simpa [dist_eq_norm] using Metric.mem_closedBall.mp hu
      have htri : ‖u‖ ≤ ‖s / circleMap 0 r₁ θ‖ + ‖u - s / circleMap 0 r₁ θ‖ := norm_le_insert' _ _
      dsimp only [R₂]
      linarith
    have hslice_diff : ∀ s ∈ Metric.ball s₀ ρ, ∀ θ : ℝ,
        DifferentiableOn ℂ (fun u : ℂ => h (circleMap 0 r₁ θ, u))
          (Metric.closedBall (s / circleMap 0 r₁ θ) δ) := by
      intro s hs θ u hu
      have hu_R2 : u ∈ Metric.closedBall (0 : ℂ) R₂ := hmem_ball s hs θ hu
      have hmem_V : (circleMap 0 r₁ θ, u) ∈ openDisk r₀ ×ˢ openDisk r₀ :=
        hK_sub ⟨circleMap_mem_sphere 0 hr₁_pos.le θ, hu_R2⟩
      have hh_at := hh.differentiableAt (hprod_open.mem_nhds hmem_V)
      exact (hh_at.comp u ((differentiableAt_const _).prodMk differentiableAt_id))
        |>.differentiableWithinAt
    have hF_cont : ∀ s ∈ Metric.ball s₀ ρ, Continuous (F s) := by
      intro s hs
      refine hh.continuousOn.comp_continuous
        ((continuous_circleMap 0 r₁).prodMk
          (continuous_const.div (continuous_circleMap 0 r₁)
            (fun θ => circleMap_ne_center hr₁_pos.ne'))) ?_
      intro θ
      exact hK_sub ⟨circleMap_mem_sphere 0 hr₁_pos.le θ,
        hmem_ball s hs θ (Metric.mem_closedBall_self hδ_pos.le)⟩
    have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s)
        (volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
      filter_upwards [Metric.ball_mem_nhds s₀ hρ_pos] with s hs
      exact (hF_cont s hs).aestronglyMeasurable
    have hF_int : IntervalIntegrable (F s₀) volume 0 (2 * Real.pi) :=
      (hF_cont s₀ (Metric.mem_ball_self hρ_pos)).intervalIntegrable 0 (2 * Real.pi)
    -- Continuity (hence measurability) of F' s₀ via centered Cauchy integral
    have hF'_cont : Continuous (F' s₀) := by
      have hrew_F' : F' s₀ = fun θ : ℝ =>
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            ∫ φ in (0 : ℝ)..(2 * Real.pi),
              deriv (circleMap 0 δ) φ •
                ((circleMap 0 δ φ) ^ (-2 : ℤ) •
                  h (circleMap 0 r₁ θ, s₀ / circleMap 0 r₁ θ + circleMap 0 δ φ))) /
            circleMap 0 r₁ θ := by
        funext θ
        dsimp only [F']
        rw [deriv_eq_centered_circleIntegral hδ_pos (hslice_diff s₀ (Metric.mem_ball_self hρ_pos) θ)]
        rfl
      rw [hrew_F']
      let G : ℝ → ℝ → ℂ := fun θ φ =>
        deriv (circleMap 0 δ) φ •
          ((circleMap 0 δ φ) ^ (-2 : ℤ) •
            h (circleMap 0 r₁ θ, s₀ / circleMap 0 r₁ θ + circleMap 0 δ φ))
      have hG_cont : Continuous (Function.uncurry G) := by
        have hdcm : Continuous (fun q : ℝ × ℝ => deriv (circleMap 0 δ) q.2) := by
          have : (fun q : ℝ × ℝ => deriv (circleMap 0 δ) q.2) =
              (fun q : ℝ × ℝ => circleMap 0 δ q.2 * Complex.I) := by
            funext q; exact deriv_circleMap 0 δ q.2
          rw [this]
          exact ((continuous_circleMap 0 δ).comp continuous_snd).mul continuous_const
        have hpow : Continuous (fun q : ℝ × ℝ => (circleMap 0 δ q.2) ^ (-2 : ℤ)) :=
          ((continuous_circleMap 0 δ).comp continuous_snd).zpow₀ (-2 : ℤ)
            (fun q => Or.inl (circleMap_ne_center hδ_pos.ne'))
        have hh_comp : Continuous (fun q : ℝ × ℝ =>
            h (circleMap 0 r₁ q.1, s₀ / circleMap 0 r₁ q.1 + circleMap 0 δ q.2)) := by
          refine hh.continuousOn.comp_continuous
            (((continuous_circleMap 0 r₁).comp continuous_fst).prodMk
              ((continuous_const.div ((continuous_circleMap 0 r₁).comp continuous_fst)
                (fun q => circleMap_ne_center hr₁_pos.ne')).add
                ((continuous_circleMap 0 δ).comp continuous_snd))) ?_
          intro q
          apply hK_sub
          refine ⟨circleMap_mem_sphere 0 hr₁_pos.le q.1, ?_⟩
          apply hmem_ball s₀ (Metric.mem_ball_self hρ_pos) q.1
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
          simp [abs_of_pos hδ_pos]
        exact hdcm.smul (hpow.smul hh_comp)
      have hint_cont : Continuous (fun θ : ℝ => ∫ φ in (0 : ℝ)..(2 * Real.pi), G θ φ) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG_cont 0 (2 * Real.pi)
      exact (continuous_const.mul hint_cont).div (continuous_circleMap 0 r₁)
        (fun θ => circleMap_ne_center hr₁_pos.ne')
    have h_bound : ∀ᵐ θ : ℝ ∂volume, θ ∈ Set.uIoc 0 (2 * Real.pi) →
        ∀ s ∈ Metric.ball s₀ ρ, ‖F' s θ‖ ≤ M / (δ * r₁) := by
      refine Filter.Eventually.of_forall (fun θ _ s hs => ?_)
      dsimp only [F']
      have hcm_norm : ‖circleMap 0 r₁ θ‖ = r₁ := by
        simp [abs_of_pos hr₁_pos]
      rw [norm_div, hcm_norm]
      have hderiv_le :
          ‖deriv (fun u : ℂ => h (circleMap 0 r₁ θ, u)) (s / circleMap 0 r₁ θ)‖ ≤ M / δ :=
        norm_deriv_le_of_norm_le_sphere hδ_pos (hslice_diff s hs θ)
          (fun u hu => hM_bound (circleMap 0 r₁ θ) (circleMap_mem_sphere 0 hr₁_pos.le θ) u
            (hmem_ball s hs θ (Metric.sphere_subset_closedBall hu)))
      calc
        ‖deriv (fun u : ℂ => h (circleMap 0 r₁ θ, u)) (s / circleMap 0 r₁ θ)‖ / r₁
            ≤ (M / δ) / r₁ := div_le_div_of_nonneg_right hderiv_le hr₁_pos.le
        _ = M / (δ * r₁) := div_div M δ r₁
    have h_diff : ∀ᵐ θ : ℝ ∂volume, θ ∈ Set.uIoc 0 (2 * Real.pi) →
        ∀ s ∈ Metric.ball s₀ ρ, HasDerivAt (fun x => F x θ) (F' s θ) s := by
      refine Filter.Eventually.of_forall (fun θ _ s hs => ?_)
      have hslice_at : HasDerivAt (fun u : ℂ => h (circleMap 0 r₁ θ, u))
          (deriv (fun u : ℂ => h (circleMap 0 r₁ θ, u)) (s / circleMap 0 r₁ θ))
          (s / circleMap 0 r₁ θ) :=
        ((hslice_diff s hs θ).differentiableAt (Metric.closedBall_mem_nhds _ hδ_pos)).hasDerivAt
      have hdiv_at : HasDerivAt (fun x : ℂ => x / circleMap 0 r₁ θ) (1 / circleMap 0 r₁ θ) s :=
        (hasDerivAt_id s).div_const (circleMap 0 r₁ θ)
      have hcomp := hslice_at.comp s hdiv_at
      have hval : deriv (fun u : ℂ => h (circleMap 0 r₁ θ, u)) (s / circleMap 0 r₁ θ) *
          (1 / circleMap 0 r₁ θ) = F' s θ := by
        dsimp only [F']
        ring
      rw [← hval]
      exact hcomp
    have hInt_deriv := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds s₀ hρ_pos) hF_meas hF_int hF'_cont.aestronglyMeasurable
      h_bound intervalIntegrable_const h_diff).2
    have hp_deriv : HasDerivAt p
        (-(2 * (Real.pi : ℂ))⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), F' s₀ θ) s₀ := by
      have hfun : p = fun s => -(2 * (Real.pi : ℂ))⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), F s θ :=
        funext hp_rew
      rw [hfun]
      exact hInt_deriv.const_mul (-(2 * (Real.pi : ℂ))⁻¹)
    exact hp_deriv.differentiableAt.differentiableWithinAt
  -- 2. Evaluate p 0 = -h (0, 0) via Cauchy's integral formula on ball 0 r₁
  have hp0 : p 0 = -h (0, 0) := by
    have hslice0 : DifferentiableOn ℂ (fun z₁ : ℂ => -h (z₁, 0)) (openDisk r₀) := by
      intro z₁ hz₁
      have hmem : (z₁, (0 : ℂ)) ∈ openDisk r₀ ×ˢ openDisk r₀ := ⟨hz₁, zero_mem_openDisk hr₀_pos⟩
      exact ((hh.differentiableAt (hprod_open.mem_nhds hmem)).comp z₁
        (differentiableAt_id.prodMk (differentiableAt_const (0 : ℂ)))).neg.differentiableWithinAt
    have hcl_sub : Metric.closedBall (0 : ℂ) r₁ ⊆ openDisk r₀ := Metric.closedBall_subset_ball hr₁_lt
    have hcauchy :=
      Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        (c := (0 : ℂ)) (w := (0 : ℂ)) (R := r₁) (f := fun z₁ : ℂ => -h (z₁, 0))
        Set.countable_empty (Metric.mem_ball_self hr₁_pos)
        (hslice0.continuousOn.mono hcl_sub)
        (fun z hz => hslice0.differentiableAt
          (Metric.isOpen_ball.mem_nhds (hcl_sub (Metric.ball_subset_closedBall hz.1))))
    have hfun_eq : (fun z₁ : ℂ => -h (z₁, (0 : ℂ) / z₁) / z₁) =
        (fun z₁ : ℂ => (z₁ - 0)⁻¹ • (-h (z₁, 0))) := by
      funext z₁
      simp [div_eq_inv_mul, smul_eq_mul]
    show (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        circleIntegral (fun z₁ : ℂ => -h (z₁, (0 : ℂ) / z₁) / z₁) 0 r₁ = -h (0, 0)
    rw [hfun_eq]
    simpa [smul_eq_mul] using hcauchy
  have hp0_ne : p 0 ≠ 0 := by rw [hp0]; exact neg_ne_zero.mpr hh0
  -- 3. Unit neighborhood openDisk ε₁
  have hprod_pos : 0 < r₀ * r₁ := mul_pos hr₀_pos hr₁_pos
  have hp_cont0 : ContinuousAt p 0 :=
    hp_diff.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hprod_pos)
  have hp_ne_ev : ∀ᶠ s in 𝓝 (0 : ℂ), p s ≠ 0 := hp_cont0.eventually_ne hp0_ne
  rw [Metric.eventually_nhds_iff] at hp_ne_ev
  rcases hp_ne_ev with ⟨δ₁, hδ₁_pos, hδ₁_ne⟩
  set ε₁ : ℝ := min δ₁ (r₀ * r₁)
  have hε₁_pos : 0 < ε₁ := lt_min hδ₁_pos hprod_pos
  have hε₁_le : ε₁ ≤ r₀ * r₁ := min_le_right _ _
  have hp_unit : IsHolomorphicUnitOn (openDisk ε₁) p :=
    ⟨hp_diff.mono (openDisk_mono hε₁_le), fun s hs =>
      hδ₁_ne (lt_of_lt_of_le (Metric.mem_ball.mp hs) (min_le_left _ _))⟩
  -- 4. Normalized period 2πi and residue +1
  refine ⟨hp_diff, hp0, hp0_ne, ε₁, hε₁_pos, hε₁_le, hp_unit, ?_, ?_⟩
  · intro s hs
    have hps_ne : p s ≠ 0 := hp_unit.2 s hs
    have hfun_pull : (fun z₁ : ℂ => -h (z₁, s / z₁) / (p s * z₁)) =
        (fun z₁ : ℂ => (p s)⁻¹ • (-h (z₁, s / z₁) / z₁)) := by
      funext z₁
      simp only [smul_eq_mul, div_eq_mul_inv, mul_inv]
      ring
    rw [hfun_pull, circleIntegral.integral_smul, smul_eq_mul]
    have hmul_p :
        circleIntegral (fun z₁ : ℂ => -h (z₁, s / z₁) / z₁) 0 r₁ =
          (2 * (Real.pi : ℂ) * Complex.I) * p s := by
      dsimp only [p]
      rw [← mul_assoc, mul_inv_cancel₀ two_pi_I_ne_zero', one_mul]
    rw [hmul_p]
    field_simp [hps_ne]
  · have hcont_res : ContinuousAt (fun z₁ : ℂ => -h (z₁, 0) / p 0) 0 := by
      have hh0_cont : ContinuousAt (fun z₁ : ℂ => h (z₁, (0 : ℂ))) 0 :=
        (hh.continuousOn.continuousAt
          (hprod_open.mem_nhds ⟨zero_mem_openDisk hr₀_pos, zero_mem_openDisk hr₀_pos⟩)).comp
          (continuousAt_id.prodMk continuousAt_const)
      exact hh0_cont.neg.div_const (p 0)
    have hlim_aux : Tendsto (fun z₁ : ℂ => -h (z₁, 0) / p 0) (𝓝[≠] (0 : ℂ)) (𝓝 (1 : ℂ)) := by
      have hval : -h (0, 0) / p 0 = 1 := by rw [← hp0, div_self hp0_ne]
      rw [← hval]
      exact hcont_res.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim_aux.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z₁ hz₁
    have hz₁_ne : z₁ ≠ 0 := hz₁
    field_simp [hz₁_ne, hp0_ne]

end ArchimedeanHeightPairing.NonHolder.AppendixB
