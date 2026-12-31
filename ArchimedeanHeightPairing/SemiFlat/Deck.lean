module

public import ArchimedeanHeightPairing.SemiFlat.Unfold
public import ArchimedeanHeightPairing.SemiFlat.Algebra
public import ArchimedeanHeightPairing.Symplectic.Unit
import Mathlib.Tactic

/-!
# The deck transformations and compact supports on their covering space
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Classical Pointwise

namespace ArchimedeanHeightPairing.SemiFlat

open Elliptic Two Elliptic.Curvature Lelong ArchimedeanHeightPairing.LocalGeometry.TestFunction

variable {τ t : ℂ → ℂ} {s z : ℂ} {p : Plane} {f : Plane → ℝ} {T : Plane → Plane → ℝ}



theorem shift_hol (ht : AnalyticAt ℂ t p.1) : ContDiffAt ℂ ω (Symplectic.shift t) p :=
  contDiffAt_fst.prodMk (contDiffAt_snd.add (ht.contDiffAt.comp p contDiffAt_fst))

theorem shift_der (ht : AnalyticAt ℂ t p.1) (v : Plane) :
    fderiv ℂ (Symplectic.shift t) p v = tilt (deriv t p.1) v := by
  have h := (hasFDerivAt_fst (𝕜 := ℂ) (p := p)).prodMk
    (hasFDerivAt_snd.add (ht.differentiableAt.hasFDerivAt.comp p hasFDerivAt_fst))
  rw [show fderiv ℂ (Symplectic.shift t) p = _ from h.fderiv]
  change (v.1,v.2 + fderiv ℂ t p.1 v.1) = (v.1,v.2 + v.1 * deriv t p.1)
  rw [← fderiv_apply_one_eq_deriv, ← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]

@[expose] def period (τ : ℂ → ℂ) (l : Grid) (s : ℂ) := lin (τ s) l.val

@[expose] def deck (τ : ℂ → ℂ) (l : Grid) := Symplectic.shift (period τ l)

theorem period_hol (ha : AnalyticAt ℂ τ s) (l : Grid) :
    AnalyticAt ℂ (period τ l) s :=
  analyticAt_const.add (ha.mul analyticAt_const)

theorem deck_hol (ha : AnalyticAt ℂ τ p.1) (l : Grid) :
    ContDiffAt ℂ ω (deck τ l) p := shift_hol (period_hol ha l)

theorem deck_der (ha : AnalyticAt ℂ τ p.1) (l : Grid) (v : Plane) :
    fderiv ℂ (deck τ l) p v = tilt (deriv (period τ l) p.1) v :=
  shift_der (period_hol ha l) _

theorem deck_lin (τ : ℂ → ℂ) (l : Grid) (s w : ℂ) :
    deck τ l (s,lin (τ s) w) = (s,lin (τ s) (l.val + w)) := by
  simp [deck,period,Symplectic.shift,map_add,add_comm]

/-- Periodicity of a function or a form, respectively. -/
@[expose] def Invariant (τ : ℂ → ℂ) (f : Plane → ℝ) (s : ℂ) :=
  ∀ z l, f (deck τ l (s,z)) = f (s,z)

@[expose] def Descends (τ : ℂ → ℂ) (T : Plane → Plane → ℝ) (s : ℂ) :=
  ∀ z l, T (deck τ l (s,z)) ∘ tilt (deriv (period τ l) s) = T (s,z)

theorem Descends.vertical (h : Descends τ T s) : Invariant τ (Vt T) s := by
  intro z l
  simpa only [Vt,Function.comp_apply,tilt_vert] using congrFun (h z l) vert

theorem Descends.sub {T' : Plane → Plane → ℝ} (h : Descends τ T s)
    (h' : Descends τ T' s) : Descends τ (T-T') s :=
  fun z l => congrArg₂ (· - ·) (h z l) (h' z l)

theorem Descends.add {T' : Plane → Plane → ℝ} (h : Descends τ T s)
    (h' : Descends τ T' s) : Descends τ (T+T') s :=
  fun z l => congrArg₂ (· + ·) (h z l) (h' z l)

theorem germ {φ : Plane → Prop} (ha : ∀ᶠ t in 𝓝 s, ∀ w, φ (t,w)) : ∀ᶠ p in 𝓝 (s,z), φ p :=
  (continuousAt_fst.tendsto.eventually ha).mono fun _ h => h _

theorem descends_dd (ha : AnalyticAt ℂ τ s) (hf : ∀ z, Reg f (s,z))
    (hp : ∀ᶠ t in 𝓝 s, Invariant τ f t) : Descends τ (minusDDC f) s := by
  intro z l
  have he : f ∘ deck τ l =ᶠ[𝓝 (s,z)] f := by
    filter_upwards [continuousAt_fst.tendsto.eventually hp] with p h
    exact h _ l
  have hr : Reg f (deck τ l (s,z)) := hf _
  funext v
  rw [← minusDDC_congr he,minusDDC_comp hr.here (deck_hol (p := (s,z)) ha l),
    deck_der (p := (s,z)) ha]
  rfl

@[expose] def realPoint (τ : ℂ → ℂ) (p : Plane) := betti (τ p.1) p.2
@[expose] def weighted (τ : ℂ → ℂ) (f : Plane → ℝ) (p : Plane) :=
  Cut.weight (realPoint τ p) * f p

theorem smoothPoint (ha : AnalyticAt ℂ τ p.1) (hi : 0 < (τ p.1).im) :
    ContDiffAt ℝ ∞ (realPoint τ) p := by
  have hτ := ((ha.contDiffAt (n := ∞)).restrict_scalars ℝ).comp p contDiffAt_fst
  have hre := Complex.reCLM.contDiff.contDiffAt.comp p hτ
  have him := Complex.imCLM.contDiff.contDiffAt.comp p hτ
  have hr := (Complex.reCLM.contDiff (n := ∞)).contDiffAt.comp p
    (show ContDiffAt ℝ ∞ Prod.snd p from contDiffAt_snd)
  have hy := ((Complex.imCLM.contDiff (n := ∞)).contDiffAt.comp p
    (show ContDiffAt ℝ ∞ Prod.snd p from contDiffAt_snd)).div him hi.ne'
  have hb := (Complex.ofRealCLM.contDiff.contDiffAt.comp p (hr.sub (hre.mul hy))).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp p hy).mul (contDiffAt_const (c := Complex.I)))
  refine hb.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  exact (Complex.re_add_im (realPoint τ q)).symm

theorem weighted_reg (ha : AnalyticAt ℂ τ p.1) (hi : 0 < (τ p.1).im) (hf : Reg f p) :
    Reg (weighted τ f) p := by
  filter_upwards [hf,continuousAt_fst.tendsto.eventually ha.eventually_analyticAt,
    continuousAt_fst.tendsto.eventually
      ((Complex.continuous_im.continuousAt.comp ha.continuousAt).eventually
        (eventually_gt_nhds hi))] with q h hq hq'
  exact (Cut.smooth.contDiffAt.comp q (smoothPoint hq hq')).mul h

theorem weighted_far (ha : AnalyticAt ℂ τ p.1) (hi : 0 < (τ p.1).im)
    (h : 3 < ‖realPoint τ p‖) : weighted τ f =ᶠ[𝓝 p] fun _ => 0 := by
  filter_upwards [(smoothPoint ha hi).continuousAt.norm.eventually (eventually_gt_nhds h)]
    with q hq
  rw [weighted,Cut.zero hq.le,zero_mul]

theorem weighted_bounded (ha : AnalyticAt ℂ τ s) (hi : 0 < (τ s).im) (f : Plane → ℝ) :
    BoundedSupport (weighted τ f) s := by
  let r := ‖τ s‖ + 1
  refine ⟨closedBall 0 (3+r*3),isCompact_closedBall _ _,?_⟩
  filter_upwards [ha.continuousAt.norm.eventually (eventually_lt_nhds
    (show ‖τ s‖ < r by unfold r; linarith)),
    (Complex.continuous_im.continuousAt.comp ha.continuousAt).eventually
      (eventually_gt_nhds hi)] with t ht hp
  intro z hz
  let w := betti (τ t) z
  have hw : 3 ≤ ‖w‖ := by
    by_contra! hb
    apply hz
    rw [mem_closedBall_zero_iff,← lin_betti hp z,lin_apply]
    exact (norm_add_le _ _).trans (add_le_add
      (by rw [Complex.norm_real,Real.norm_eq_abs]; exact (Complex.abs_re_le_norm w).trans hb.le)
      (by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
          exact mul_le_mul ht.le ((Complex.abs_im_le_norm w).trans hb.le) (abs_nonneg _)
            ((norm_nonneg _).trans ht.le)))
  change Cut.weight w * f (t,z) = 0
  rw [Cut.zero hw,zero_mul]

end ArchimedeanHeightPairing.SemiFlat
