module

public import ArchimedeanHeightPairing.Holder.Sample
public import ArchimedeanHeightPairing.Holder.Shell
import Mathlib.Tactic

/-!
# A uniform integrable bound on the two-point difference
-/

public section
noncomputable section

open Filter Set Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry
open scoped Topology ContDiff

namespace ArchimedeanHeightPairing

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace Y] [ChartedSpace B Y] {π : Y → ℂ}

namespace Cross

variable (c : Cross B π) {s t b b' y : ℂ} {d j : Bool} {r ρ : ℝ}
variable {P : Profile} {g : ℂ → ℝ}

@[expose] def masked (r : ℝ) (j d : Bool) (P : Profile) (s b : ℂ) :=
  (c.domain r j s d).indicator (fun z => P (c.sample s d b z))

theorem masked_le {M : ℝ} (hm : 0 ≤ M) (hM : ∀ z ∈ c.box r, |P z| ≤ M)
    (hs : s ≠ 0) (hr : c.scale s < r) (hb : b ∈ c.roots) (j d : Bool) (y : ℂ) :
    |c.masked r j d P s b y| ≤ M := by
  by_cases h : y ∈ c.domain r j s d
  · rw [masked, indicator_of_mem h]
    exact hM _ (c.sample_mem hs hr hb h)
  · rwa [masked, indicator_of_notMem h, abs_zero]

theorem mask_mul (r : ℝ) (j d : Bool) (P : Profile) (g : ℂ → ℝ) (s b : ℂ) :
    (fun y => c.masked r j d P s b y * g y) =
      (c.domain r j s d).indicator (fun y => P (c.sample s d b y) * g y) := by
  funext y
  by_cases h : y ∈ c.domain r j s d <;> simp [masked, h]

theorem mask_integral (r : ℝ) (j d : Bool) (P : Profile) (g : ℂ → ℝ) (s b : ℂ) :
    (∫ y in ball (0 : ℂ) r, c.masked r j d P s b y * g y) =
      (∫ y in c.domain r j s d, P (c.sample s d b y) * g y) := by
  have h := c.domain_measurable r j s d
  rw [c.mask_mul, integral_indicator h, Measure.restrict_restrict h,
    inter_eq_self_of_subset_left (show c.domain r j s d ⊆ ball (0 : ℂ) r from fun _ e => e.1.1)]

variable {c}

theorem Controlled.pair_bound (h : c.Controlled r P) (hr : r ≤ 1) (hg : LogWeight g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s t b b' : ℂ} {d j : Bool} {ρ : ℝ},
    0 < ρ → ρ ≤ 1 → c.close s t ρ → s ≠ 0 → t ≠ 0 → c.scale s < r → c.scale t < r →
    b ∈ c.roots → b' ∈ c.roots → c.Matched s t d b b' →
    ∀ y ∈ ball (0 : ℂ) r, y ≠ 0 →
      |c.masked r j d P s b y * g y - c.masked r j d P t b' y * g y| ≤
        c.errorBound s t C ρ y := by
  obtain ⟨M, hm, hM⟩ := h.bound
  let K := h.choose
  have hk : LipschitzOnWith K P (c.box r) := h.choose_spec
  let C : ℝ := max (2*M) (K * (1 + c.speed) : ℝ)
  have hc : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  refine ⟨C, hc, ?_⟩
  intro s t b b' d j ρ hp hd he hs ht hs' ht' hb hb' hpair y hy hn
  have hy' := (mem_ball_zero_iff.mp hy).le.trans hr
  have h1 : |c.masked r j d P s b y - c.masked r j d P t b' y| ≤ C := by
    refine (abs_sub _ _).trans (le_trans ?_ (le_max_left _ _))
    linarith [c.masked_le hm hM hs hs' hb j d y, c.masked_le hm hM ht ht' hb' j d y]
  rw [← sub_mul, abs_mul, errorBound]
  have h2 : 0 ≤ (c.shell s t).indicator (fun _ => C * (4 / ρ)) y :=
    indicator_nonneg (fun _ _ => by positivity) _
  by_cases hu : ρ ≤ ‖y‖ ∧ y ∈ c.shell s t
  · rw [indicator_of_mem hu.2]
    exact (mul_le_mul h1 (hg.small hp hu.1 hy') (abs_nonneg _) hc).trans
      (le_add_of_nonneg_left (by unfold majorant; positivity))
  apply le_add_of_le_of_nonneg _ h2
  have h3 : |c.masked r j d P s b y - c.masked r j d P t b' y| ≤ C * ρ * ‖y‖⁻¹ := by
    by_cases hd' : ρ ≤ ‖y‖
    · have hh : y ∈ c.domain r j s d ↔ y ∈ c.domain r j t d := by
        constructor
        · exact fun e => by_contra fun h' => hu ⟨hd', c.shell_of_missing e h'⟩
        · exact fun e => by_contra fun h' => hu ⟨hd', (c.shell_comm t s) ▸ c.shell_of_missing e h'⟩
      by_cases ha : y ∈ c.domain r j s d
      · rw [masked, masked, indicator_of_mem ha, indicator_of_mem (hh.mp ha), ← Real.dist_eq]
        refine (hk.dist_le_mul _ (c.sample_mem hs hs' hb ha) _
          (c.sample_mem ht ht' hb' (hh.mp ha))).trans ?_
        refine (mul_le_mul_of_nonneg_left
          (hpair.sample_bound hp hd he hs ht hb hb' hd' ha.1.2) K.coe_nonneg).trans ?_
        rw [← mul_assoc]
        exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le).trans
          (le_mul_of_one_le_right (by positivity : 0 ≤ C * ρ) (inv_ge_one hn hy'))
      · rw [masked, masked, indicator_of_notMem ha, indicator_of_notMem (mt hh.mpr ha),
          sub_zero, abs_zero]
        positivity
    rw [mul_assoc]
    apply h1.trans
    apply le_mul_of_one_le_right hc
    rw [← div_eq_mul_inv, one_le_div (norm_pos_iff.mpr hn)]
    exact le_of_not_ge hd'
  refine (mul_le_mul_of_nonneg_right h3 (abs_nonneg _)).trans ?_
  rw [mul_assoc (C * ρ)]
  exact mul_le_mul_of_nonneg_left (hg.bound hn hy') (by positivity)

end Cross
end ArchimedeanHeightPairing
