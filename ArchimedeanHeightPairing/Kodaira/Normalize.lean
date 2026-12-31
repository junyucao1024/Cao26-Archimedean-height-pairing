module

public import ArchimedeanHeightPairing.Kodaira.Critical
import Mathlib.Tactic

/-!
# Multiplicative coordinates on the normalized components
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Kodaira

open ArchimedeanHeightPairing.Cubic Scroll Embedded WeierstrassCurve
open ArchimedeanHeightPairing.NonHolder.Core
open Elliptic (Base)
open ArchimedeanHeightPairing.Weierstrass

variable {n : ℕ} {b d : Fin 2} {s t u v w : ℂ} {p e : P2}
    {x y : Raw} {A B : Triple}

variable {hn : n = 1 ∨ n = 2} {a c' : Base}


open Sphere

@[expose] def move (s : ℂ) (a : Base) : Base :=
  if a = (↑(0:ℂ)) then ↑(0:ℂ) else base 1 (invChart a + s)

@[simp] theorem move_zero (s : ℂ) : move s (↑(0:ℂ)) = ↑(0:ℂ) :=
  ite_eq_left rfl

theorem move_nonzero (s : ℂ) (ha : a ≠ (↑(0:ℂ))) : move s a ≠ (↑(0:ℂ)) := by
  rw [move,ite_eq_right ha]
  exact invChart.map_target (mem_univ _)

theorem move_cancel (s : ℂ) (a : Base) : move (-s) (move s a) = a := by
  by_cases h : a = (↑(0:ℂ))
  · simp [h]
  rw [move,ite_eq_right (move_nonzero s h),move,ite_eq_right h]
  change invChart.symm (invChart (invChart.symm _) + -s) = a
  rw [invChart.right_inv (mem_univ _),add_neg_cancel_right,invChart.left_inv h]

theorem move_finite (h : 1 + s*t ≠ 0) : move s ↑t = ↑(t/(1+s*t)) := by
  by_cases ht : t = 0
  · simp [ht]
  have he : t⁻¹+s = (1+s*t)/t := by field_simp
  rw [move,ite_eq_right (show (↑t:Base) ≠ ↑(0:ℂ) from fun h => ht (OnePoint.coe_injective h)),invChart_coe,he,
    ←base_swap zero_ne_one (div_ne_zero h ht),inv_div]
  rfl

theorem move_hol (s : ℂ) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (move s) := by
  intro a
  by_cases h : a = (↑(0:ℂ))
  · subst a
    apply contMDiffAt_iff_source.mpr
    suffices ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun t : ℂ => move s ↑t) 0 from this.contMDiffWithinAt
    have hd : ContDiffAt ℂ ω (fun t : ℂ => t / (1 + s*t)) 0 := by
      apply ContDiffAt.div <;> first | fun_prop | simp
    refine ((base_hol 0 _).comp _ hd.contMDiffAt).congr_of_eventuallyEq ?_
    have hc : Continuous (fun t : ℂ => 1 + s*t) := by fun_prop
    filter_upwards [hc.continuousAt.eventually_ne (by simp : 1+s*0 ≠ 0)] with t ht
    exact move_finite ht
  have hi : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω invChart a := by
    have hc := contMDiffOn_chart (I := 𝓘(ℂ)) (n := ω) (x := (OnePoint.infty : Base))
    rw [chartAt_infty] at hc
    exact hc.contMDiffAt (invChart.open_source.mem_nhds h)
  refine ((base_hol 1 _).comp _ (hi.add (contMDiffAt_const (c := s)))).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.eventually_mem h] with y hy
  exact ite_eq_right hy

/-- The first component has coordinate z=v/(u+v). Thus t=z/(1-z).
The conic is already marked at zero and infinity. -/
@[expose] def relabel (i : Fin n) : Base → Base := move (if i.val = 0 then -1 else 0)

@[simp] theorem relabel_zero (i : Fin n) : relabel i (↑(0:ℂ)) = ↑(0:ℂ) := move_zero _

@[simp] theorem relabel_infty (i : Fin n) :
    relabel i OnePoint.infty = if i.val = 0 then ↑(-1:ℂ) else OnePoint.infty := by
  simp only [relabel,move,OnePoint.infty_ne_coe,↓reduceIte,invChart_infty,zero_add]
  split
  · rw [←base_swap zero_ne_one (show (-1:ℂ) ≠ 0 by norm_num),inv_neg_one,base_finite]
  exact base_infty

theorem relabel_hol (i : Fin n) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (relabel i) := move_hol _

theorem relabel_bijective (i : Fin n) : Function.Bijective (relabel i) := by
  let s : ℂ := if i.val = 0 then -1 else 0
  refine ⟨Function.LeftInverse.injective (g := move (-s)) (move_cancel s),?_⟩
  intro a
  exact ⟨move (-s) a,by simpa only [neg_neg,s,relabel] using move_cancel (-s) a⟩

theorem relabel_immersion (i : Fin n) (a : Base) :
    Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ) (relabel i) a) :=
  Polarization.injective_of_inverse (relabel_hol i a) (move_hol _ _) (Eventually.of_forall
    (move_cancel (if i.val = 0 then -1 else 0)))

end ArchimedeanHeightPairing.Kodaira
