module

public import ArchimedeanHeightPairing.Asymptotic.LogWeight
import Mathlib.Tactic

/-!
# A power saving for each sheet

There are two error terms. The omitted central disc has radius at most
the scale of the crossing. On the rest of the disc we use the distance
between the first jet of the sheet and the first jet of the axis.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {π : Y → ℂ}

namespace Cross

variable (c : Cross B π) {s b y x : ℂ} {d : Bool}
variable {r : ℝ} {j : Bool} {P : Profile} {g : ℂ → ℝ}

theorem sample_continuous (s : ℂ) (r : ℝ) (j d : Bool) (b : ℂ) :
    ContinuousOn (c.sample s d b) (c.domain r j s d) := by
  intro y hy
  have h := c.sheet_hol s b hy.1.2 (c.valid hy)
  have hd := (h.fderiv_right (m := (0 : ℕ∞ω)) (by simp)).continuousAt
  exact ((c.graph_hol s b hy).continuousAt.prodMk
    (hd.clm_apply (continuousAt_const (y := (1 : ℂ))))).continuousWithinAt

variable {c}

namespace Controlled

theorem weighted {U : Set ℂ} {u : ℂ → Plane × ℂ} (h : c.Controlled r P)
    (hr : r ≤ 1) (hg : LogWeight g) (hU : MeasurableSet U) (hs : U ⊆ ball 0 r)
    (hu : ContinuousOn u U) (hm : MapsTo u U (c.box r)) :
    IntegrableOn (fun y => P (u y) * g y) U := by
  obtain ⟨C, _, hC⟩ := h.bound
  exact ((hg.integrable hr).mono_set hs).bdd_mul (c := C)
    ((h.continuous.comp hu hm).aestronglyMeasurable hU)
      ((ae_restrict_mem hU).mono fun _ hy => hC _ (hm hy))

theorem axis (h : c.Controlled r P) (hr : r ≤ 1) (hg : LogWeight g) :
    IntegrableOn (fun y => P (axisPoint y) * g y) (ball 0 r) :=
  h.weighted hr hg measurableSet_ball Subset.rfl
    (by unfold axisPoint; fun_prop) (fun _ hy => c.axis_mem hy)

theorem moving (h : c.Controlled r P) (hr : r ≤ 1) (hg : LogWeight g) (hs : s ≠ 0)
    (he : c.scale s < r) (hb : b ∈ c.roots) (j d : Bool) :
    IntegrableOn (fun y => P (c.sample s d b y) * g y) (c.domain r j s d) :=
  h.weighted hr hg (c.domain_measurable _ _ _ _) (fun _ hy => hy.1.1)
    (c.sample_continuous _ _ _ _ _) (fun _ hy => c.sample_mem hs he hb hy)

theorem compare (h : c.Controlled r P) (hr : r ≤ 1) (hg : LogWeight g)
    (j d : Bool) (hb : b ∈ c.roots) :
    ∃ C : ℝ, ∀ s, s ≠ 0 → c.scale s < r → ∀ y ∈ base r d, y ≠ 0 →
      |(c.domain r j s d).indicator (fun z => P (c.sample s d b z) * g z) y -
        P (axisPoint y) * g y| ≤ C * c.scale s * majorant y := by
  obtain ⟨M, hM, hm⟩ := h.bound
  let K := h.choose
  have hk : LipschitzOnWith K P (c.box r) := h.choose_spec
  let T := max 1 c.speed
  let C := max M (K * T : ℝ)
  have hc : 0 ≤ C := hM.trans (le_max_left _ _)
  refine ⟨C, ?_⟩
  intro s hs he y hy hn
  have hy' := (mem_ball_zero_iff.mp hy.1).le.trans hr
  have h₀ := c.axis_mem hy.1
  have hp := c.scale_pos s
  calc
    _ ≤ (C * c.scale s * ‖y‖⁻¹) * |g y| := by
      by_cases hd : y ∈ c.domain r j s d
      · rw [indicator_of_mem hd, ← sub_mul, abs_mul]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        have hd₁ : dist (c.sample s d b y) (axisPoint y) ≤ T * c.scale s * ‖y‖⁻¹ := by
          simp only [sample, graph, axisPoint, Prod.dist_eq, dist_zero_right, dist_self]
          have hn' : c.scale s ≤ T * c.scale s * ‖y‖⁻¹ := by
            have ht : c.scale s ≤ T * c.scale s :=
              le_mul_of_one_le_left hp.le (le_max_left _ _)
            exact ht.trans (le_mul_of_one_le_right (hp.le.trans ht) (inv_ge_one hn hy'))
          exact max_le (max_le ((c.x_le hs hb hd).trans hn') (hp.le.trans hn'))
            ((c.slope_decay hs hb hd).trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le) (by positivity)))
        rw [← Real.dist_eq]
        exact (hk.dist_le_mul _ (c.sample_mem hs he hb hd) _ h₀).trans <|
          (mul_le_mul_of_nonneg_left hd₁ K.coe_nonneg).trans <| by
            rw [← mul_assoc, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le) (by positivity)
      · rw [indicator_of_notMem hd, zero_sub, abs_neg, abs_mul]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        have hl := c.missing hy hd
        have hl' : 1 ≤ c.scale s * ‖y‖⁻¹ := by
          rw [← div_eq_mul_inv, one_le_div (norm_pos_iff.mpr hn)]
          exact hl
        rw [mul_assoc]
        exact ((hm _ h₀).trans (le_max_left _ _)).trans (le_mul_of_one_le_right hc hl')
    _ ≤ _ := by
      rw [mul_assoc (C * c.scale s)]
      exact mul_le_mul_of_nonneg_left (hg.bound hn hy') (mul_nonneg hc hp.le)

theorem sheet_error (h : c.Controlled r P) (hp : 0 < r) (hr : r ≤ 1) (hg : LogWeight g)
    (j d : Bool) (hb : b ∈ c.roots) :
    Rapid (fun s => (∫ y in c.domain r j s d, P (c.sample s d b y) * g y) -
      ∫ y in base r d, P (axisPoint y) * g y) := by
  obtain ⟨C, hC⟩ := h.compare hr hg j d hb
  apply ((c.scale_rapid.const_mul C).mul (∫ y in base r d, majorant y)).mono
  filter_upwards [self_mem_nhdsWithin, c.scale_rapid.tendsto.eventually (gt_mem_nhds hp)] with s hs he
  have hm := c.domain_measurable r j s d
  have hs₁ : c.domain r j s d ⊆ base r d := fun _ h' => h'.1
  have h₁ := (h.moving hr hg hs he hb j d).integrable_indicator hm
  have h₂ := (h.axis hr hg).mono_set (show base r d ⊆ ball 0 r from inter_subset_left)
  have hi : (∫ y in base r d, (c.domain r j s d).indicator
      (fun z => P (c.sample s d b z) * g z) y) =
      ∫ y in c.domain r j s d, P (c.sample s d b y) * g y := by
    rw [integral_indicator hm, Measure.restrict_restrict hm, inter_eq_self_of_subset_left hs₁]
  rw [← hi, ← integral_sub h₁.integrableOn h₂, ← Real.norm_eq_abs, ← integral_const_mul]
  apply norm_integral_le_of_norm_le
  · exact ((majorant_integrable r).mono_set inter_subset_left).const_mul _
  · filter_upwards [ae_restrict_mem (base_measurable r d), ae_punctured] with y hy hn
    exact hC s hs he y hy hn

end Controlled
end Cross
end ArchimedeanHeightPairing
