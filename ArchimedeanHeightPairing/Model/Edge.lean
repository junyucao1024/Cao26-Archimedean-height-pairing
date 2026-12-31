module

public import ArchimedeanHeightPairing.Model.Step
import Mathlib.Tactic

/-!
# The part lost at the neck

Use the same integrable majorant as for specialization of the forms.
No derivative of a moving cutoff enters this argument.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {E X B Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace Y] [ChartedSpace B Y]
    {D : Degeneration E X 1} {t s : ℂ}

namespace Resolution

open ArchimedeanHeightPairing.Cross ArchimedeanHeightPairing.LocalGeometry.Snc Model

variable {R : Resolution B Y D t} {c : Cross B R.π} {r : ℝ} {V : Frame X}
    {H w q : Y → ℝ} {k a : ℝ} {F : DiscForm Y} {d : ℕ}

theorem tiny {U : Set ℂ} {f : ℂ → ℝ} {C ρ : ℝ}
    (hU : MeasurableSet U) (hr : r ≤ 1) (hs : U ⊆ ball 0 r) (hC : 0 ≤ C)
    (hρ : 0 ≤ ρ) (hf : ∀ y ∈ U, |f y| ≤ C) (hz : ∀ y ∈ U, ρ ≤ ‖y‖ → f y = 0) :
    |∫ y in U, f y| ≤ C * ρ * ∫ y in ball (0 : ℂ) r, majorant y := by
  have hi : (∫ y in ball (0 : ℂ) r, U.indicator f y) = ∫ y in U, f y := by
    rw [integral_indicator hU, Measure.restrict_restrict hU, inter_eq_self_of_subset_left hs]
  rw [← hi, ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((majorant_integrable r).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_punctured] with y hy hn
  have hm := plain.bound hn ((mem_ball_zero_iff.mp hy).le.trans hr)
  rw [abs_one, mul_one] at hm
  have hp := mul_nonneg (mul_nonneg hC hρ) ((inv_nonneg.mpr (norm_nonneg _)).trans hm)
  by_cases hu : y ∈ U
  · rw [indicator_of_mem hu, Real.norm_eq_abs]
    by_cases he : ρ ≤ ‖y‖
    · rwa [hz y hu he, abs_zero]
    have hh : 1 ≤ ρ * ‖y‖⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (norm_pos_iff.mpr hn)]
      exact le_of_not_ge he
    rw [mul_assoc]
    exact (hf y hu).trans <| le_mul_of_one_le_right hC
      (hh.trans (mul_le_mul_of_nonneg_left hm hρ))
  rwa [indicator_of_notMem hu, norm_zero]

@[expose] def clipped (R : Resolution B Y D t) (H : Y → ℝ) (d : ℕ) (y : Y) :=
  step (H y / ell (R.π y)) ^ d

theorem lift_clip (hs : s ≠ 0) (x : level D.π (s + t)) :
    R.lifted (R.clipped H d) s x = step (R.lifted H s x / ell s) ^ d := by
  change step (_ / ell (R.π (R.up s x))) ^ d = _
  rw [R.up_base hs]
  rfl

theorem clip_continuous (hc : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Continuous (R.lifted H s)) (d : ℕ) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), Continuous (R.lifted (R.clipped H d) s) := by
  filter_upwards [self_mem_nhdsWithin, hc] with s hs h
  rw [show R.lifted (R.clipped H d) s = _ from funext (lift_clip hs)]
  exact (smooth.continuous.comp (h.div_const (ell s))).pow d

theorem Fits.edge (h : R.Fits c r V) (J : c.Jet F r) (hw : c.Weight r w)
    (hH : Formula c r H (fun _ => a) q k) (ha : a = 0 ∨ a = 1)
    (hd : d ≠ 0) (m j : Bool) (i : Bool × ℂ) (hi : i ∈ c.labels) :
    Rapid (fun s => ∫ y in c.domain r j s i.1,
      mode m (c.jetWeight w J.coeff (c.sample s i.1 i.2 y)) *
      (R.clipped H d (c.e.symm (c.graph s i.1 i.2 y)) - a)) := by
  obtain ⟨C, hC, hC'⟩ := (J.controlled hw).bound
  have hq : ContinuousOn (fun z => |q (c.e.symm z)|) (closedBall (0 : Plane) r) :=
    fun z hz => (hH.second z hz).continuousAt.abs.continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_closedBall _ _).bddAbove_image hq
  apply (((radius_rapid k).const_mul C).mul (∫ y in ball (0 : ℂ) r, majorant y)).mono
  filter_upwards [admissible_near R.inside, tendsto_logLength.eventually (eventually_gt_atTop 0),
    tendsto_logLength.eventually (eventually_gt_atTop (4 * M)),
    c.scale_rapid.tendsto.eventually (gt_mem_nhds h.pos)] with s hs hl h₀ he
  have hb := c.label_mem.mp hi
  refine tiny (c.domain_measurable _ _ _ _) h.small (fun _ hy => hy.1.1) hC
    (Real.exp_pos _).le ?_ ?_
  · intro y hy
    have hm (x : ℝ) : |mode m x| = |x| := by cases m <;> simp [mode]
    rw [abs_mul, hm]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Model.abs_sub ha d _)).trans
      (hC' _ (c.sample_mem hs.1 he hb hy))
  intro y hy hu
  have hp := R.sheet_base c hi (h.mem hs he hi hy) (c.valid hy)
  have hm := (c.graph_mem hs.1 he hb hy).1
  have hh := hH.eq _ hm (hp.trans_ne hs.1)
  have hq' : |q (c.e.symm (c.graph s i.1 i.2 y))| ≤ M :=
    hM (mem_image_of_mem _ (ball_subset_closedBall hm))
  rw [clipped, hh, hp, show (c.graph s i.1 i.2 y).2 = y from rfl, close hd ha (Model.edge hl (hq'.trans (by linarith)) hu
    ((mem_ball_zero_iff.mp hy.1.1).le.trans h.small)), sub_self, mul_zero]

end Resolution
end ArchimedeanHeightPairing
