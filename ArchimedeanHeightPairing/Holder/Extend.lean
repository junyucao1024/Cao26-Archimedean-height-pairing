module

public import ArchimedeanHeightPairing.Holder.Control
import Mathlib.Tactic

/-!
# The usual Hölder inequality including the puncture
-/

public section
noncomputable section

open Filter Set Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry
open scoped Topology ContDiff

namespace ArchimedeanHeightPairing
namespace Holder

variable {f g : ℂ → ℝ} {s t : ℂ} {a b C ρ : ℝ} {n m : ℕ}

theorem Near.small {r : ℝ} (hr : 0 < r) (hn : 0 < n) (hc : 0 ≤ C)
    {U : Set ℂ} (hu : U ∈ 𝓝[≠] (0 : ℂ))
    (h : ∀ s ∈ U, ∀ t ∈ U, ∀ ρ : ℝ, 0 < ρ → ρ ≤ r → ‖s - t‖ ≤ ρ ^ n →
      |f s - f t| ≤ C * ρ) : Near f := by
  have hp : 0 < r ^ n / 2 := by positivity
  refine ⟨n, hn, C, hc, U ∩ ball 0 (r ^ n / 2),
    inter_mem hu (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hp)), ?_⟩
  intro s hs t ht ρ hρ _ he
  rcases le_total ρ r with h' | h'
  · exact h s hs.1 t ht.1 ρ hρ h' he
  refine (h s hs.1 t ht.1 r hr le_rfl ?_).trans (mul_le_mul_of_nonneg_left h' hc)
  have hs' := mem_ball_zero_iff.mp hs.2
  have ht' := mem_ball_zero_iff.mp ht.2
  linarith [norm_sub_le s t]

theorem Bound.rpow (h : Bound f n C s t) (hn : 0 < n) (hc : 0 ≤ C)
    (hst : ‖s - t‖ ≤ 1) : |f s - f t| ≤ C * ‖s - t‖ ^ (n : ℝ)⁻¹ := by
  by_cases e : s = t
  · rw [e, sub_self, abs_zero]
    positivity
  exact h _ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr e)) _)
    (Real.rpow_le_one (norm_nonneg _) hst (by positivity))
    (Real.rpow_inv_natCast_pow (norm_nonneg _) hn.ne').ge

theorem of_rpow (hn : 0 < n) (hc : 0 ≤ C)
    (h : |f s - f t| ≤ C * ‖s - t‖ ^ (n : ℝ)⁻¹) : Bound f n C s t := by
  intro ρ hp _ he
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hc)
  exact (pow_le_pow_iff_left₀ (by positivity) hp.le hn.ne').mp
    (by rwa [Real.rpow_inv_natCast_pow (norm_nonneg _) hn.ne'])

@[expose] def fill (f : ℂ → ℝ) (a : ℝ) (s : ℂ) : ℝ := if s = 0 then a else f s

@[simp] theorem fill_zero : fill f a 0 = a := ite_eq_left rfl

theorem fill_of_ne (hs : s ≠ 0) : fill f a s = f s := ite_eq_right hs

theorem Value.estimates (h : Value f a) :
    ∃ n : ℕ, 0 < n ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧
      ∀ s ∈ ball (0 : ℂ) r, ∀ t ∈ ball (0 : ℂ) r,
        |fill f a s - fill f a t| ≤ C * ‖s - t‖ ^ (n : ℝ)⁻¹ := by
  obtain ⟨n, hn, C, hc, U, hu, hh⟩ := h.near
  obtain ⟨R, hR, hU⟩ := Metric.mem_nhdsWithin_iff.mp hu
  let r := min R (1 / 2 : ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 / 2 := min_le_right _ _
  refine ⟨n, hn, C, hc, r, hr, hr', ?_⟩
  have hne : ∀ s ∈ ball (0 : ℂ) r, s ≠ 0 → s ∈ U :=
    fun _ hs hs' => hU ⟨ball_subset_ball (min_le_left _ _) hs, hs'⟩
  have H : ∀ s ∈ ball (0 : ℂ) r, s ≠ 0 → ∀ t ∈ ball (0 : ℂ) r, t ≠ 0 →
      |f s - f t| ≤ C * ‖s - t‖ ^ (n : ℝ)⁻¹ := by
    intro s hs hs' t ht ht'
    apply (hh _ (hne s hs hs') _ (hne t ht ht')).rpow hn hc
    linarith [norm_sub_le s t, mem_ball_zero_iff.mp hs, mem_ball_zero_iff.mp ht]
  have H0 : ∀ s ∈ ball (0 : ℂ) r, s ≠ 0 →
      |f s - a| ≤ C * ‖s - 0‖ ^ (n : ℝ)⁻¹ := by
    intro s hs hn'
    refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub h.tendsto).abs
      (((tendsto_const_nhds.sub (tendsto_nhdsWithin_of_tendsto_nhds
        (s := ({0} : Set ℂ)ᶜ) tendsto_id)).norm.rpow_const
          (Or.inr (by positivity))).const_mul C) ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hr),
      self_mem_nhdsWithin] with t ht he
    exact H s hs hn' t ht he
  intro s hs t ht
  by_cases hs' : s = 0
  · subst s
    by_cases ht' : t = 0
    · rw [ht', sub_self, abs_zero]
      positivity
    rw [fill_zero, fill_of_ne ht', abs_sub_comm, norm_sub_rev]
    exact H0 t ht ht'
  rw [fill_of_ne hs']
  by_cases ht' : t = 0
  · rw [ht', fill_zero]
    exact H0 s hs hs'
  rw [fill_of_ne ht']
  exact H s hs hs' t ht ht'

theorem Value.extend (h : Value f a) :
    ∃ r p C : ℝ, 0 < r ∧ 0 < p ∧ 0 ≤ C ∧
      ∀ s ∈ ball (0 : ℂ) r, ∀ t ∈ ball (0 : ℂ) r,
        |fill f a s - fill f a t| ≤ C * ‖s - t‖ ^ p := by
  obtain ⟨n, hn, C, hc, r, hr, _, he⟩ := h.estimates
  exact ⟨r, (n : ℝ)⁻¹, C, hr, by positivity, hc, he⟩

end Holder
end ArchimedeanHeightPairing
