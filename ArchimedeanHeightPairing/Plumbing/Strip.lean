module

public import ArchimedeanHeightPairing.Plumbing.Moment
public import Mathlib.Analysis.Complex.Convex
import Mathlib.Tactic

/-!
# Logarithmic coordinates on the open annulus of a node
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
variable {s z : ℂ}

@[expose] def unwind (v : Plane) : Plane := (exp v.2,v.1 * exp (-v.2))

@[expose] def strip (s : ℂ) (r : ℝ) := {z : ℂ | ‖unwind (s,z)‖ < r}

theorem unwind_mul (v : Plane) : (unwind v).1 * (unwind v).2 = v.1 := by
  simp only [unwind,exp_neg]
  field_simp

theorem unwind_log (s : ℂ) (hz : z ≠ 0) : unwind (s,log z) = (z,s/z) := by
  simp [unwind,exp_neg,exp_log hz,div_eq_mul_inv]

theorem unwind_hol (v : Plane) : ContDiffAt ℂ ω unwind v := by unfold unwind; fun_prop

theorem unwind_deriv (s z : ℂ) :
    HasDerivAt (fun w => unwind (s,w)) (logDir (unwind (s,z))) z := by
  have hh := (hasDerivAt_id' z).neg.cexp.const_mul s
  simpa [unwind,logDir] using! (hasDerivAt_exp z).prodMk hh

theorem unwind_jac (v : Plane) : jac unwind v = -1 := by
  have h := (hasFDerivAt_snd (𝕜 := ℂ) (p := v))
  have a := (hasDerivAt_exp v.2).comp_hasFDerivAt v h
  have b := (hasFDerivAt_fst (𝕜 := ℂ) (p := v)).mul
    ((hasDerivAt_exp (-v.2)).comp_hasFDerivAt v h.neg)
  have he : HasFDerivAt unwind _ v := a.prodMk b
  rw [jac,he.fderiv,Two.det]
  simp [horiz,vert,exp_neg,smul_eq_mul]

theorem strip_open (s : ℂ) (r : ℝ) : IsOpen (strip s r) :=
  isOpen_lt (by unfold unwind; fun_prop) continuous_const

theorem strip_convex (hs : s ≠ 0) (hr : 0 < r) : Convex ℝ (strip s r) := by
  have h : strip s r =
      {z : ℂ | z.re < Real.log r} ∩ {z : ℂ | Real.log (‖s‖/r) < z.re} := by
    ext z
    simp only [strip,mem_ofPred_eq,unwind,Prod.norm_def,max_lt_iff,norm_mul,Complex.norm_exp,
      neg_re,Real.exp_neg,←div_eq_mul_inv,mem_inter_iff]
    rw [Real.lt_log_iff_exp_lt hr,Real.log_lt_iff_lt_exp (div_pos (norm_pos_iff.mpr hs) hr),
      div_lt_iff₀ (Real.exp_pos _),div_lt_iff₀ hr,mul_comm r]
  rw [h]
  exact (convex_halfSpace_re_lt _).inter (convex_halfSpace_re_gt _)

theorem invariant_strip (hf : ∀ p ∈ ball (0:Plane) r, AnalyticAt ℂ (average f) p)
    (hs : s ≠ 0) (hr : 0 < r) {w : ℂ} (hz : z ∈ strip s r) (hw : w ∈ strip s r) :
    average f (unwind (s,z)) = average f (unwind (s,w)) := by
  let g := fun t => average f (unwind (s,t))
  have hd (t : ℂ) (ht : t ∈ strip s r) : HasDerivAt g 0 t := by
    have ha := hf _ (mem_ball_zero_iff.mpr ht)
    have h := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt t (unwind_deriv s t)
    rw [invariant ha] at h
    exact h
  exact (strip_open _ _).is_const_of_deriv_eq_zero (strip_convex hs hr).isPreconnected
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) hz hw

end ArchimedeanHeightPairing.Plumbing
