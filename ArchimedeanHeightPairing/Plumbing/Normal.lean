module

public import ArchimedeanHeightPairing.Plumbing.Average
import Mathlib.Tactic

/-!
# A product preserving change of variables with prescribed Jacobian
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

open Two

@[expose] def adjust (G : Plane → ℂ) (p : Plane) :=
  (exp (G p) * p.1,exp (-G p) * p.2)

theorem adjust_mul (G : Plane → ℂ) (p : Plane) :
    (adjust G p).1 * (adjust G p).2 = p.1 * p.2 := by
  rw [adjust,exp_neg]
  dsimp
  field_simp

theorem adjust_jac {G : Plane → ℂ} (h : DifferentiableAt ℂ G p) :
    jac (adjust G) p = 1 + fderiv ℂ G p (logDir p) := by
  have hh := h.hasFDerivAt
  have h₁ := ((hasDerivAt_exp _).comp_hasFDerivAt p hh).mul hasFDerivAt_fst
  have h₂ := ((hasDerivAt_exp _).comp_hasFDerivAt p hh.neg).mul hasFDerivAt_snd
  have he : HasFDerivAt (adjust G) _ p := h₁.prodMk h₂
  rw [jac,he.fderiv,Two.det,Two.eval _ (logDir p)]
  simp [horiz,vert,exp_neg,smul_eq_mul,logDir]
  field_simp
  ring

theorem logarithmic_ratio (hf : Continuous (fun t => f (turn t p)))
    (ha : AnalyticAt ℂ (primitive f) p) (hb : AnalyticAt ℂ (average f) p)
    (hne : average f p ≠ 0) :
    f p = average f p * jac (adjust (primitive f / average f)) p := by
  let G := primitive f / average f
  have h : AnalyticAt ℂ G p := ha.div hb hne
  have he : G * average f =ᶠ[𝓝 p] primitive f := by
    filter_upwards [hb.continuousAt.eventually_ne hne] with q hq
    exact div_mul_cancel₀ _ hq
  have d := h.differentiableAt.hasFDerivAt.mul hb.differentiableAt.hasFDerivAt
  have e := congrArg (fun L : Plane →L[ℂ] ℂ => L (logDir p)) (he.fderiv_eq.symm.trans d.fderiv)
  change fderiv ℂ (primitive f) p (logDir p) = G p * fderiv ℂ (average f) p (logDir p) +
    average f p * fderiv ℂ G p (logDir p) at e
  rw [invariant hb,mul_zero,zero_add,logarithmic hf ha] at e
  rw [adjust_jac h.differentiableAt,mul_add,mul_one,←e,add_sub_cancel]

/-- The new coordinates keep the base product exactly. The normalized
coefficient is holomorphic in the base and agrees with the old one at zero. -/
theorem normal (hf : AnalyticAt ℂ f 0) (hne : f 0 ≠ 0) :
    ∃ (A : ℂ → ℂ) (ρ : Plane → Plane), AnalyticAt ℂ A 0 ∧ A 0 = f 0 ∧
      ContDiffAt ℂ ω ρ 0 ∧ ρ 0 = 0 ∧ jac ρ 0 ≠ 0 ∧ (∀ p, (ρ p).1 * (ρ p).2 = p.1 * p.2) ∧
      ∀ᶠ p in 𝓝 (0:Plane), f p = A (p.1 * p.2) * jac ρ p := by
  obtain ⟨A,hA,h0,he⟩ := factor hf
  let G := primitive f / average f
  have ha := analytic_primitive hf
  have hb := analytic_average hf
  have hd : average f 0 ≠ 0 := by rwa [average_zero]
  have hg : ContDiffAt ℂ ω G 0 := (ha.div hb hd).contDiffAt
  have hρ : ContDiffAt ℂ ω (adjust G) 0 := by unfold adjust; fun_prop
  have h : ∀ᶠ p in 𝓝 (0:Plane), f p = A (p.1 * p.2) * jac (adjust G) p := by
    obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
    filter_upwards [ha.eventually_analyticAt,hb.eventually_analyticAt,
      hb.continuousAt.eventually_ne hd,ball_mem_nhds (0:Plane) hr,he] with p h₁ h₂ hn hp hq
    rw [←hq]
    apply logarithmic_ratio _ h₁ h₂ hn
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have h₃ : AnalyticAt ℂ f (turn t p) :=
      hr' (by rwa [mem_ball_zero_iff,turn_norm,←mem_ball_zero_iff])
    exact h₃.continuousAt.comp (f := fun t => turn t p) (by unfold turn; fun_prop)
  refine ⟨A,adjust G,hA,h0,hρ,by simp [adjust],?_,adjust_mul G,h⟩
  exact (mul_ne_zero_iff.mp (h.self_of_nhds.symm.trans_ne hne)).2

end ArchimedeanHeightPairing.Plumbing
