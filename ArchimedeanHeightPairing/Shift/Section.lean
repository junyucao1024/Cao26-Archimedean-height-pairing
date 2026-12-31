module

public import ArchimedeanHeightPairing.Weierstrass.Fibration
import Mathlib.Tactic

/-!
# The two opposite translating sections in homogeneous coordinates
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Shift

open ArchimedeanHeightPairing.Cubic Scroll Embedded WeierstrassCurve
open ArchimedeanHeightPairing.Weierstrass

variable {n : ℕ} {b d : Fin 2} {s t u v w : ℂ} {p e : P2}
    {x y : Raw} {A B : Triple}



inductive Sign where
  | forward
  | backward
deriving DecidableEq

namespace Sign

@[expose] def flip : Sign → Sign
  | forward => backward
  | backward => forward

@[simp] theorem flip_flip (δ : Sign) : δ.flip.flip = δ := by cases δ <;> rfl

/-- The sign of the leading term in the fibre's second affine coordinate. -/
@[expose] def sign : Sign → ℂ
  | forward => 1
  | backward => -1

@[expose] def slope : Sign → ℂ
  | forward => -2
  | backward => 1

@[expose] def first (b : Fin 2) (s : ℂ) : ℂ := if b = 0 then 2 else 2*s^4

@[expose] def second (δ : Sign) (b : Fin 2) (s : ℂ) : ℂ :=
  if b = 0 then 2 * δ.slope + δ.sign*s^6 else 2 * δ.slope*s^6 + δ.sign

@[expose] def sectionPoint (δ : Sign) (b : Fin 2) (s : ℂ) : P2 :=
  pair (first b s) (δ.second b s)

theorem sign_forward (s : ℂ) : forward.second 0 s = -4 + s^6 := by
  simp [second,slope,sign]
  ring

theorem sign_backward (s : ℂ) : backward.second 0 s = 2 - s^6 := by
  simp [second,slope,sign]
  ring

theorem second_flip (δ : Sign) (n : ℕ) (b : Fin 2) (s : ℂ) :
    δ.flip.second b s = (W n b s).toAffine.negY (first b s) (δ.second b s) := by
  cases δ <;> fin_cases b <;>
    simp [Affine.negY,W,model,opposite,ArchimedeanHeightPairing.Cubic.normal,first,second,flip,slope,sign] <;> ring

theorem on_section (δ : Sign) (hn : n = 1 ∨ n = 2) (b : Fin 2) (s : ℂ) :
    On (W n b s) (δ.sectionPoint b s) := by
  rw [sectionPoint,on_affine]
  rcases hn with rfl|rfl <;> cases δ <;> fin_cases b <;>
    norm_num [affine,W,model,opposite,ArchimedeanHeightPairing.Cubic.normal,first,second,slope,sign] <;> ring

/-- No singular point has horizontal coordinate two, even at a bad parameter. -/
theorem smooth_two (hn : n = 1 ∨ n = 2) (h : On (model n s) (pair 2 v)) :
    Smooth (model n s) (pair 2 v) := by
  rw [smooth_pair,Affine.nonsingular_iff']
  have hh := on_pair.mp h
  refine ⟨hh,?_⟩
  by_contra! he
  rw [Affine.equation_iff'] at hh
  simp only [model,ArchimedeanHeightPairing.Cubic.normal] at hh he
  have hv : v = -1 := by linear_combination he.2 / 2
  have ha : s ^ n = 13 := by linear_combination he.1 - hv
  have hb : (s^6 - 3)^2 = 0 := by
    rw [hv] at hh
    linear_combination -hh
  have hc := sq_eq_zero_iff.mp hb
  rcases hn with rfl | rfl
  · rw [pow_one] at ha
    rw [ha] at hc
    norm_num at hc
  rw [show s^6 = (s^2)^3 by ring,ha] at hc
  norm_num at hc

theorem smooth (δ : Sign) (hn : n = 1 ∨ n = 2) (s : ℂ) :
    (model n s).toAffine.Nonsingular 2 (δ.second 0 s) :=
  smooth_pair.mp (smooth_two hn (δ.on_section hn 0 s))

@[expose] def marked (δ : Sign) (hn : n = 1 ∨ n = 2) (s : ℂ) :
    (model n s).toAffine.Point := .some _ _ (δ.smooth hn s)

theorem point_marked (δ : Sign) (hn : n = 1 ∨ n = 2) (s : ℂ) :
    point (δ.marked hn s) = δ.sectionPoint 0 s :=
  point_some _

theorem marked_forward (hn : n = 1 ∨ n = 2) (s : ℂ) :
    point (forward.marked hn s) = pair 2 (-4+s^6) := by
  rw [point_marked,sectionPoint,sign_forward]; rfl

theorem marked_flip (δ : Sign) (hn : n = 1 ∨ n = 2) (s : ℂ) :
    δ.flip.marked hn s = -δ.marked hn s := by
  rw [marked,marked,Affine.Point.neg_some]
  exact Param.some_ext rfl (δ.second_flip n 0 s)

theorem hol (δ : Sign) (b : Fin 2) : ContMDiff 𝓘(ℂ) P ω (δ.sectionPoint b) := by
  intro z
  apply pair_hol
  · apply contMDiffAt_iff_contDiffAt.mpr
    unfold first
    by_cases h : b = 0 <;> simp [h] <;> fun_prop
  · apply contMDiffAt_iff_contDiffAt.mpr
    unfold second
    by_cases h : b = 0 <;> simp [h] <;> fun_prop

end Sign

end ArchimedeanHeightPairing.Shift
