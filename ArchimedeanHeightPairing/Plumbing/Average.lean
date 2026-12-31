module

public import ArchimedeanHeightPairing.Plumbing.Strip
import Mathlib.Tactic

/-!
# The invariant part of a holomorphic germ factors through the base
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis
open scoped Topology ContDiff Manifold Classical

namespace ArchimedeanHeightPairing.Plumbing
open Elliptic

open Complex MeasureTheory
open scoped Real

variable {f : Plane → ℂ} {p : Plane} {r : ℝ}

theorem factor (hf : AnalyticAt ℂ f 0) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ A 0 = f 0 ∧
      ∀ᶠ p in 𝓝 (0 : Plane), average f p = A (p.1*p.2) := by
  have h := analytic_average hf
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp h.eventually_analyticAt
  let b := (↑(r/2):ℂ)
  have hn : b ≠ 0 := ofReal_ne_zero.mpr (half_pos hr).ne'
  let A := fun s : ℂ => average f (b,s/b)
  have hb : (b,(0:ℂ)/b) ∈ ball (0:Plane) r := by
    rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff,zero_div,norm_zero]
    exact ⟨by rw [show ‖b‖ = r/2 by simp [b,hr.le]]; exact half_lt_self hr,hr⟩
  have ha : AnalyticAt ℂ A 0 :=
    (show AnalyticAt ℂ (average f) _ from hu hb).comp (f := fun s => (b,s/b))
      (by apply ContDiffAt.analyticAt; fun_prop)
  have he : ∀ᶠ p in 𝓝 (0:Plane), p.1 ≠ 0 → p.2 ≠ 0 → average f p = A (p.1*p.2) := by
    have ht : Tendsto (fun p : Plane => (b,p.1*p.2/b)) (𝓝 0) (𝓝 (b,(0:ℂ)/b)) := by
      simpa using (show Continuous (fun p : Plane => (b,p.1*p.2/b)) by fun_prop).continuousAt
        (x := (0:Plane)) |>.tendsto
    filter_upwards [ball_mem_nhds (0:Plane) hr,ht.eventually (isOpen_ball.eventually_mem hb)] with p hp hq
    intro hx hy
    have hz : unwind (p.1*p.2,log p.1) = p := by
      rw [unwind_log _ hx,mul_div_cancel_left₀ _ hx]
    have hz' : log p.1 ∈ strip (p.1*p.2) r := by
      change ‖unwind _‖ < _
      rw [hz]
      exact mem_ball_zero_iff.mp hp
    have hw : log b ∈ strip (p.1*p.2) r := by
      change ‖unwind _‖ < _
      rw [unwind_log _ hn]
      exact mem_ball_zero_iff.mp hq
    simpa only [hz,unwind_log _ hn] using
      invariant_strip (f := f) (fun _ h => hu h) (mul_ne_zero hx hy) hr hz' hw
  have hA : AnalyticAt ℂ (fun p : Plane => A (p.1*p.2)) 0 := by
    apply ha.comp_of_eq (f := fun p : Plane => p.1*p.2)
    · apply ContDiffAt.analyticAt; fun_prop
    · simp
  have heq : ∀ᶠ p in 𝓝 (0:Plane), average f p = A (p.1*p.2) := by
    filter_upwards [h.eventually_analyticAt,hA.eventually_analyticAt,
      eventually_eventually_nhds.mpr he] with p hp hq hh
    by_contra hne
    have hD := (dense_compl_singleton (0:ℂ)).prod (dense_compl_singleton (0:ℂ))
    obtain ⟨q,hq,hg,hd⟩ := ((mem_closure_iff_frequently.mp (hD p)).and_eventually
      (hh.and ((hp.continuousAt.sub hq.continuousAt).eventually_ne (sub_ne_zero.mpr hne)))).exists
    exact (sub_ne_zero.mp hd) (hg hq.1 hq.2)
  refine ⟨A,ha,?_,heq⟩
  simpa only [average_zero,Prod.fst_zero,Prod.snd_zero,mul_zero] using heq.self_of_nhds.symm

end ArchimedeanHeightPairing.Plumbing
