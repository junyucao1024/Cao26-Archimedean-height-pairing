module

public import ArchimedeanHeightPairing.Holder.Extend
import Mathlib.Tactic

/-!
# Extension on the entire open disc
-/

public section
noncomputable section
open Set Filter Metric
open scoped Topology

namespace ArchimedeanHeightPairing.Holder

variable {f g : ℂ → ℝ} {a : ℝ} {z : ℂ}

/-- Ordinary two-point Hölder estimates in a neighbourhood of each
point. No behaviour is imposed at the outer boundary of the disc. -/
@[expose] def Local (f : ℂ → ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ < 1 → ∃ r p C : ℝ, 0 < r ∧ 0 < p ∧ 0 ≤ C ∧
    ∀ s ∈ ball z r, ∀ t ∈ ball z r, |f s - f t| ≤ C * ‖s - t‖ ^ p

theorem Local.continuous (h : Local f) : ContinuousOn f (ball 0 1) := by
  intro z hz
  obtain ⟨r,p,C,hr,hp,_,he⟩ := h z (mem_ball_zero_iff.mp hz)
  have ht : Tendsto (fun s => C * ‖s - z‖ ^ p) (𝓝 z) (𝓝 0) := by
    simpa [Real.zero_rpow hp.ne'] using
      ((((show Tendsto (fun s : ℂ => s) (𝓝 z) (𝓝 z) from tendsto_id).sub_const z).norm.rpow_const (Or.inr hp.le)).const_mul C)
  refine ContinuousAt.continuousWithinAt (s := ball 0 1) ?_
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ((isOpen_ball.eventually_mem (mem_ball_self (x := z) hr)).mono fun s hs => by
      rw [Real.norm_eq_abs]; exact he s hs z (mem_ball_self hr)) ht

theorem local_of_values (h : ∀ t : ℂ, ‖t‖ < 1 → Value (fun s => f (s+t)) (f t)) : Local f := by
  intro t ht
  obtain ⟨r,p,C,hr,hp,hc,he⟩ := (h t ht).extend
  have hh (s : ℂ) : fill (fun z => f (z + t)) (f t) (s-t) = f s := by
    by_cases hn : s = t
    · simp [hn]
    rw [fill_of_ne (sub_ne_zero.mpr hn), sub_add_cancel]
  refine ⟨r,p,C,hr,hp,hc,fun x hx y hy => ?_⟩
  rw [mem_ball, dist_eq_norm] at hx hy
  have he' := he _ (mem_ball_zero_iff.mpr hx) _ (mem_ball_zero_iff.mpr hy)
  rwa [hh, hh, sub_sub_sub_cancel_right] at he'

theorem fill_local (h : Value f a)
    (hr : ∀ t : ℂ, t ≠ 0 → ‖t‖ < 1 → Value (fun s => f (s+t)) (f t)) :
    Local (fill f a) := by
  apply local_of_values
  intro t ht
  by_cases hn : t = 0
  · subst t
    simp only [add_zero, fill_zero]
    apply h.congr
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (fill_of_ne hs).symm
  rw [fill_of_ne hn]
  apply (hr t hn ht).congr
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (show ∀ᶠ s in 𝓝 (0 : ℂ), s + t ≠ 0 from
      (continuousAt_id.add continuousAt_const).eventually_ne (by simp [hn]))] with s hs
  exact (fill_of_ne hs).symm

end ArchimedeanHeightPairing.Holder
