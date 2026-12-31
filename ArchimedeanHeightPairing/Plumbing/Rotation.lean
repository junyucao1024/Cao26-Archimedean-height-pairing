module

public import ArchimedeanHeightPairing.Symplectic.Plane
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import Mathlib.Tactic

/-!
# Circle averages of the volume form in a nodal chart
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

@[expose] def turn (t : ℝ) (p : Plane) : Plane :=
  (exp (t*I)*p.1,exp (-(t*I))*p.2)

theorem turn_zero (p : Plane) : turn 0 p = p := by simp [turn]

theorem turn_add (t u : ℝ) (p : Plane) :
    turn (t+u) p = turn t (turn u p) := by
  simp [turn, add_mul,exp_add,mul_assoc]
  exact mul_left_comm _ _ _

theorem turn_norm (t : ℝ) (p : Plane) : ‖turn t p‖ = ‖p‖ := by
  simp [turn,Prod.norm_def,exp_neg,norm_exp_ofReal_mul_I]

theorem turn_period (p : Plane) :
    Function.Periodic (fun t => turn t p) (2*π) := by
  intro t
  have he : turn (2*π) p = p := by
    simp [turn,exp_neg,exp_two_pi_mul_I]
  exact (turn_add t _ p).trans (congrArg (turn t) he)

theorem turn_deriv (p : Plane) :
    HasDerivAt (fun t => turn t p) (I • (p.1,-p.2)) (0:ℝ) := by
  have h : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := by
    simpa using! ofRealCLM.hasDerivAt (x := 0)
  have hd := h.mul_const I
  simpa [turn,Prod.smul_mk] using
    (hd.cexp.mul_const p.1).prodMk (hd.neg.cexp.mul_const p.2)

@[expose] def average (f : Plane → ℂ) (p : Plane) : ℂ :=
  (∫ t in (0:ℝ)..2*π, f (turn t p)) / ↑(2*π)

@[expose] def primitive (f : Plane → ℂ) (p : Plane) : ℂ :=
  I * (∫ t in (0:ℝ)..2*π, (t:ℂ) * f (turn t p)) / ↑(2*π)

theorem analytic_weight (hf : AnalyticAt ℂ f 0) (w : ℝ → ℂ) (hw : Continuous w) :
    AnalyticAt ℂ (fun p => ∫ t in (0:ℝ)..2*π, w t * f (turn t p)) 0 := by
  let φ : ℝ → ℂ := fun t => exp (t*I)
  let G : Plane × ℂ → ℂ := fun q => f (q.2 * q.1.1,q.2⁻¹ * q.1.2)
  have hφ : ∀ t, φ t ∈ sphere (0:ℂ) 1 :=
    fun t => mem_sphere_zero_iff_norm.mpr (norm_exp_ofReal_mul_I t)
  have hg : ∀ y ∈ sphere (0:ℂ) 1, AnalyticAt ℂ G (0,y) := by
    intro y hy
    have hn : y ≠ 0 := by
      intro h
      simp [h] at hy
    apply hf.comp_of_eq (f := fun q : Plane × ℂ => (q.2 * q.1.1,q.2⁻¹ * q.1.2))
    · apply ContDiffAt.analyticAt
      fun_prop (disch := exact hn)
    · simp
  have hw' : Integrable w (volume.restrict (Ioc 0 (2*π))) := (hw.integrableOn_Icc (a := 0) (b := 2*π)).mono_set Ioc_subset_Icc_self
  have h := TauCeti.analyticAt_integral_smul (isCompact_sphere (0:ℂ) 1)
    (by unfold φ; fun_prop) hφ hg hw'
  simpa [G,φ,turn,exp_neg,intervalIntegral.integral_of_le (show (0:ℝ) ≤ 2*π by positivity),
    smul_eq_mul] using h

theorem analytic_average (hf : AnalyticAt ℂ f 0) : AnalyticAt ℂ (average f) 0 := by
  have h := analytic_weight hf (fun _ => 1) continuous_const
  simp only [one_mul] at h
  exact h.div_const

theorem analytic_primitive (hf : AnalyticAt ℂ f 0) : AnalyticAt ℂ (primitive f) 0 :=
  (analyticAt_const.mul (analytic_weight hf _ continuous_ofReal)).div_const

theorem average_zero (f : Plane → ℂ) : average f 0 = f 0 := by
  simp [average,turn,intervalIntegral.integral_const,Complex.real_smul,Real.pi_ne_zero]
  rfl

theorem average_turn (f : Plane → ℂ) (p : Plane) (t : ℝ) :
    average f (turn t p) = average f p := by
  have h : Function.Periodic (fun u => f (turn u p)) (2*π) := fun u =>
    congrArg f (turn_period p u)
  unfold average
  simp_rw [←turn_add]
  rw [intervalIntegral.integral_comp_add_right (fun u => f (turn u p)),zero_add,add_comm (2*π)]
  simpa using congrArg (fun z : ℂ => z / ↑(2*π)) (h.intervalIntegral_add_eq t 0)

end ArchimedeanHeightPairing.Plumbing
