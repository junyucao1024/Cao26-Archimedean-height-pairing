module

public import ArchimedeanHeightPairing.Plumbing.Rotation
import Mathlib.Tactic

/-!
# First angular moment and the logarithmic derivative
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

open intervalIntegral

theorem angular_shift {g : ℝ → ℂ} (hg : Continuous g) {T : ℝ} (hp : Function.Periodic g T)
    (t : ℝ) :
    (∫ u in (0:ℝ)..T, (u:ℂ) * g (u+t)) =
      (∫ u in (0:ℝ)..T, (u:ℂ) * g u) + T * (∫ u in (0:ℝ)..t, g u) -
        t * (∫ u in (0:ℝ)..T, g u) := by
  let h := fun u : ℝ => (u:ℂ) * g u
  have hh : Continuous h := by unfold h; fun_prop
  have e (u : ℝ) : (u:ℂ) * g (u+t) = h (u+t) - t * g (u+t) := by
    dsimp [h]
    rw [ofReal_add,add_mul,add_sub_cancel_right]
  simp_rw [e]
  rw [integral_sub (Continuous.intervalIntegrable (by fun_prop : Continuous (fun u => h (u+t))) _ _)
    (Continuous.intervalIntegrable (by fun_prop : Continuous (fun u => (t:ℂ) * g (u+t))) _ _),
    intervalIntegral.integral_const_mul, integral_comp_add_right h, integral_comp_add_right g,zero_add,add_comm T t,
    hp.intervalIntegral_add_eq t 0,zero_add]
  have hl := integral_interval_sub_interval_comm' (μ := volume) (hh.intervalIntegrable t (t+T))
    (hh.intervalIntegrable 0 T) (hh.intervalIntegrable t 0)
  have hsh := integral_comp_add_right (a := 0) (b := t) h T
  rw [zero_add] at hsh
  rw [←hsh] at hl
  have he (u : ℝ) : h (u+T) = h u + T * g u := by
    simp only [h,hp u,ofReal_add,add_mul]
  simp_rw [he] at hl
  rw [intervalIntegral.integral_add (hh.intervalIntegrable _ _) ((show Continuous (fun u => (T:ℂ)*g u) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,add_sub_cancel_left] at hl
  exact congrArg (· - (t:ℂ)*(∫ u in (0:ℝ)..T, g u)) (sub_eq_iff_eq_add'.mp hl)

theorem angular_deriv {g : ℝ → ℂ} (hg : Continuous g) {T : ℝ} (hp : Function.Periodic g T) :
    HasDerivAt (fun t => ∫ u in (0:ℝ)..T, (u:ℂ) * g (u+t))
      ((T:ℂ) * g 0 - ∫ u in (0:ℝ)..T, g u) 0 := by
  have h₁ := integral_hasDerivAt_right (hg.intervalIntegrable 0 0)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have h₂ : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := by
    simpa using! ofRealCLM.hasDerivAt (x := 0)
  have h := ((h₁.const_mul (T:ℂ)).const_add (∫ u in (0:ℝ)..T, (u:ℂ)*g u)).sub
    (h₂.mul_const (∫ u in (0:ℝ)..T, g u))
  rw [one_mul] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall (angular_shift hg hp))

@[expose] def logDir (p : Plane) : Plane := (p.1,-p.2)

theorem derivative_turn (hf : AnalyticAt ℂ f p) :
    HasDerivAt (fun t => f (turn t p)) (I * fderiv ℂ f p (logDir p)) (0:ℝ) := by
  have h := hf.differentiableAt.hasFDerivAt.restrictScalars ℝ
  have hd := (h.comp_hasDerivAt_of_eq 0 (turn_deriv p) (turn_zero p).symm)
  simpa only [ContinuousLinearMap.coe_restrictScalars',map_smul,smul_eq_mul,logDir] using! hd

theorem invariant (hf : AnalyticAt ℂ (average f) p) :
    fderiv ℂ (average f) p (logDir p) = 0 := by
  have h := derivative_turn hf
  simp_rw [average_turn] at h
  exact (mul_eq_zero.mp (h.unique (hasDerivAt_const _ _))).resolve_left I_ne_zero

theorem logarithmic (hf : Continuous (fun t => f (turn t p)))
    (ha : AnalyticAt ℂ (primitive f) p) :
    fderiv ℂ (primitive f) p (logDir p) = f p - average f p := by
  have h : Function.Periodic (fun u => f (turn u p)) (2*π) := fun u =>
    congrArg f (turn_period p u)
  have hd := ((angular_deriv hf h).const_mul I).div_const (↑(2*π):ℂ)
  have he := derivative_turn ha
  unfold primitive at he
  simp_rw [←turn_add] at he
  have e := he.unique hd
  rw [turn_zero] at e
  apply mul_left_cancel₀ I_ne_zero
  refine e.trans ?_
  unfold average
  have hπ : (↑(2*π):ℂ) ≠ 0 := by positivity
  field_simp

end ArchimedeanHeightPairing.Plumbing
