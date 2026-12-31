module

public import ArchimedeanHeightPairing.Interior.Limit
import Mathlib.Tactic

/-!
# Completeness and testing against smooth functions

Apply the cube estimate to differences. A uniform Cauchy bound for
the localized right hand side gives strong Lᵖ convergence of the
Hessian, which also permits testing the limit.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical

namespace ArchimedeanHeightPairing.Interior

variable {f g : ℕ → ℂ → ℝ} {p q : ℝ} {K L : Set ℂ} {χ : ℂ → ℝ} {z : ℂ}

variable {u v : ℂ → ℝ} {μ : Measure ℂ} {P : ENNReal}

theorem cauchy (hk : IsCompact K) (he : ∀ n, Continuous (f n))
    (h : TendstoUniformlyOn f u atTop K) (P : ENNReal) :
    Tendsto (fun w : ℕ × ℕ =>
      eLpNorm (f w.1 - f w.2) P (volume.restrict K)) atTop (𝓝 0) := by
  let μ : Measure ℂ := volume.restrict K
  let M := μ univ ^ P.toReal⁻¹
  have hm : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (by dsimp [μ]; rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top.ne)
  have ht : Tendsto (fun r : ℝ => M * ENNReal.ofReal r) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using ((ENNReal.continuous_const_mul hm).comp
      ENNReal.continuous_ofReal).continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r,hr,hr'⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
    (ht.eventually (gt_mem_nhds hε))).exists
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp h _ (half_pos hr))
  refine eventually_atTop.mpr ⟨(N,N),fun w hw => ?_⟩
  apply le_trans _ hr'.le
  refine eLpNorm_le_of_ae_bound ((he w.1).sub (he w.2)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
  rw [Pi.sub_apply,← dist_eq_norm]
  have h₁ := hN w.1 hw.1 z hz
  rw [dist_comm] at h₁
  exact (dist_triangle _ (u z) _).trans ((add_le_add h₁.le
    (hN _ hw.2 z hz).le).trans_eq (add_halves _))

theorem complete (hp : 1 ≤ P) (hf : ∀ n, MemLp (f n) P μ)
    (h : Tendsto (fun w : ℕ × ℕ => eLpNorm (f w.1 - f w.2) P μ) atTop (𝓝 0)) :
    ∃ u, MemLp u P μ ∧ Tendsto (fun n => eLpNorm (f n - u) P μ) atTop (𝓝 0) := by
  let : Fact (1 ≤ P) := ⟨hp⟩
  let F := fun n => (hf n).toLp (f n)
  have hc : CauchySeq F := by
    apply (Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm F).mpr
    exact h.congr' (Eventually.of_forall fun w =>
      eLpNorm_congr_ae ((hf w.1).coeFn_toLp.symm.sub (hf w.2).coeFn_toLp.symm))
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨u,Lp.memLp u,(Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf _ (Lp.memLp u)).mp ?_⟩
  rwa [Lp.toLp_coeFn]

theorem test [IsFiniteMeasure μ] (hp : 1 ≤ p) (hv : Continuous v)
    (hc : HasCompactSupport v) (hf : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ)
    (hu : MemLp u (ENNReal.ofReal p) μ)
    (ht : Tendsto (fun n => eLpNorm (f n - u) (ENNReal.ofReal p) μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x * v x ∂μ) atTop (𝓝 (∫ x, u x * v x ∂μ)) := by
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuous hv
  have h₁ := ENNReal.one_le_ofReal.mpr hp
  have h₂ : 0 ≤ 1 / (1:ENNReal).toReal - 1 / (ENNReal.ofReal p).toReal := by
    rw [ENNReal.toReal_one,ENNReal.toReal_ofReal (by linarith)]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one hp)
  have hl := ENNReal.Tendsto.mul_const ht
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg h₂ (measure_ne_top μ univ)))
  have hh := ENNReal.Tendsto.const_mul hl (Or.inr (ENNReal.ofReal_ne_top (r := M)))
  rw [zero_mul,mul_zero] at hh
  apply tendsto_integral_of_L1 _ (hu.aestronglyMeasurable.mul hv.aestronglyMeasurable)
  · exact Eventually.of_forall fun n =>
      ((hf n).integrable h₁).mul_bdd hv.aestronglyMeasurable (Eventually.of_forall hM)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun n => ?_)
  have hm := ((hf n).aestronglyMeasurable.mul hv.aestronglyMeasurable).sub
    (hu.aestronglyMeasurable.mul hv.aestronglyMeasurable)
  change (∫⁻ x, ‖(f n * v - u * v) x‖ₑ ∂μ) ≤ _
  rw [← eLpNorm_one_eq_lintegral_eNorm hm]
  apply le_trans _ (mul_le_mul_right
    (eLpNorm_le_eLpNorm_mul_rpow_measure_univ h₁ ((hf n).sub hu).aestronglyMeasurable) _)
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm
  refine Eventually.of_forall fun x => ?_
  simp only [Pi.sub_apply,Pi.mul_apply,← sub_mul,norm_mul,mul_comm _ ‖v x‖]
  exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)

end ArchimedeanHeightPairing.Interior
