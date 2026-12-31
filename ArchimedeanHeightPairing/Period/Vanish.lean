module

public import ArchimedeanHeightPairing.Period.Decay
import Mathlib.Tactic

/-!
# No nonzero square-integrable differential on a finitely punctured plane

The holomorphic square estimate gives removability at every missing
point. Applying the estimate once more on large discs gives vanishing.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology Classical

namespace ArchimedeanHeightPairing.Square

variable {p : ℂ → ℂ} {U : Set ℂ} {s w : ℂ} {r : ℝ}

theorem removable (hp : ∀ᶠ z in 𝓝[≠] s, AnalyticAt ℂ p z)
    (hi : Integrable (fun z => ‖p z‖^2)) :
    Tendsto p (𝓝[≠] s) (𝓝 (limUnder (𝓝[≠] s) p)) := by
  apply Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_isLittleO
    (hp.mono fun _ hz => hz.differentiableAt)
  refine (Asymptotics.isLittleO_iff_tendsto ?_).mpr ?_
  · intro z hz
    simp only [inv_eq_zero,sub_eq_zero] at hz
    simp [hz]
  have h : Tendsto (fun z => p s * (z-s)) (𝓝[≠] s) (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id (x := s))).sub
      (tendsto_const_nhds (x := s))).const_mul (p s)
  simpa only [sub_zero,div_inv_eq_mul, sub_mul] using (decay hp hi).sub h

theorem entire (hp : AnalyticOnNhd ℂ p univ)
    (hi : Integrable (fun z => ‖p z‖^2)) (w : ℂ) : p w = 0 := by
  by_contra hn
  have hc := mul_pos Real.pi_pos (pow_pos (norm_pos_iff.mpr hn) 2)
  let M := ∫ z, ‖p z‖^2
  let r := √(max (M / (Real.pi * ‖p w‖^2)) 0) + 1
  have hr : M / (Real.pi * ‖p w‖^2) < r^2 := by
    have e := le_max_left (M / (Real.pi * ‖p w‖^2)) 0
    unfold r
    nlinarith [Real.sq_sqrt (le_max_right (M / (Real.pi * ‖p w‖^2)) 0),
      Real.sqrt_nonneg (max (M / (Real.pi * ‖p w‖^2)) 0)]
  have h := (estimate (by positivity : 0 ≤ r) (hp.mono (subset_univ (closedBall w r)))).trans
    (setIntegral_le_integral hi (Eventually.of_forall fun _ => sq_nonneg _))
  exact (not_le.mpr ((div_lt_iff₀ hc).mp hr)) (by unfold M; linarith)

theorem vanish (hU : Uᶜ.Finite) (hp : AnalyticOnNhd ℂ p U)
    (hi : IntegrableOn (fun z => ‖p z‖^2) U) (hw : w ∈ U) : p w = 0 := by
  have hae : ∀ᵐ z : ℂ, z ∈ U := ae_iff.mpr (hU.countable.measure_zero volume)
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hae] at hi
  let g := fun s : ℂ => limUnder (𝓝[≠] s) p
  have he : EqOn p g U := fun z hz =>
    ((hp z hz).continuousAt.continuousWithinAt (s := {z}ᶜ)).tendsto.limUnder_eq.symm
  have hed (z : ℂ) (hz : z ∈ U) : AnalyticAt ℂ g z := by
    have ho := isClosed_compl_iff.mp hU.isClosed
    apply (hp _ hz).congr
    exact (ho.eventually_mem hz).mono fun y hy => he hy
  have ha : AnalyticOnNhd ℂ g univ := by
    intro s _
    have hn : ∀ᶠ z in 𝓝[≠] s, z ∈ U := nhdsNE_le_cofinite s (mem_cofinite.mpr hU)
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (hn.mono fun z hz => (hed z hz).differentiableAt)
    rw [← continuousWithinAt_compl_self]
    exact (removable (hn.mono hp) hi).congr' (hn.mono fun _ hz => he hz)
  rw [he hw]
  exact entire ha (hi.congr (hae.mono fun z hz => by dsimp; rw [he hz])) w

end ArchimedeanHeightPairing.Square
