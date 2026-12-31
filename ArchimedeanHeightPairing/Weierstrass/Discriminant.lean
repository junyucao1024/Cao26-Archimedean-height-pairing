module

public import ArchimedeanHeightPairing.Weierstrass.Fibres
import Mathlib.Tactic

/-!
# The finite discriminant locus on the sphere
-/

public section
noncomputable section

open Set Filter Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology Manifold ContDiff Classical LinearAlgebra.Projectivization

namespace ArchimedeanHeightPairing.Weierstrass

open ArchimedeanHeightPairing.Cubic Scroll Embedded WeierstrassCurve
open ArchimedeanHeightPairing.NonHolder.Core

variable {n : ℕ} {b d : Fin 2} {s t u v w : ℂ} {p e : P2}
    {x y : Raw} {A B : Triple}


open ArchimedeanHeightPairing.NonHolder.AppendixC.WeierstrassInvariants ArchimedeanHeightPairing.NonHolder.AppendixC.RemarkC2

@[expose] def polynomialCurve (n : ℕ) :=
  if n = 2 then appCWeierstrassPolyCurve else remarkC2WeierstrassPolyCurve

theorem polynomial_specialize (hn : n = 1 ∨ n = 2) (s : ℂ) :
    (polynomialCurve n).map (Polynomial.evalRingHom s) = model n s := by
  rcases hn with rfl | rfl <;> ext <;>
    simp [polynomialCurve,appCWeierstrassPolyCurve,remarkC2WeierstrassPolyCurve,
      model,ArchimedeanHeightPairing.Cubic.normal]

theorem polynomial_degree (n : ℕ) : (polynomialCurve n).Δ.natDegree = 24 := by
  unfold polynomialCurve
  split
  · exact appC_Delta_natDegree
  · exact remarkC2_Delta_natDegree

theorem polynomial_nonzero (n : ℕ) : (polynomialCurve n).Δ ≠ 0 := by
  intro h
  have he := polynomial_degree n
  simp [h] at he

theorem polynomial_eval (hn : n = 1 ∨ n = 2) (s : ℂ) :
    (polynomialCurve n).Δ.eval s = (model n s).Δ := by
  rw [←polynomial_specialize hn s,map_Δ]
  rfl

theorem center_singular (hn : n = 1 ∨ n = 2) : ¬ (model n 0).IsElliptic := by
  intro h
  have hm : Smooth (model n 0) (pair 0 0) :=
    (show On (model n 0) (pair 0 0) by
      rw [on_pair,Affine.equation_iff']
      rcases hn with rfl|rfl <;> norm_num [model,ArchimedeanHeightPairing.Cubic.normal]).smooth
  rw [smooth_pair,Affine.nonsingular_zero] at hm
  rcases hn with rfl|rfl <;> norm_num [model,ArchimedeanHeightPairing.Cubic.normal] at hm

@[expose] def bad (n : ℕ) : Set Elliptic.Base :=
  ((↑) : ℂ → Elliptic.Base) '' {s | ¬(model n s).IsElliptic}

theorem bad_finite (hn : n = 1 ∨ n = 2) : (bad n).Finite := by
  apply Set.Finite.image
  refine (Polynomial.finite_setOfPred_isRoot (polynomial_nonzero n)).subset ?_
  intro s h
  change ¬(model n s).IsElliptic at h
  rw [isElliptic_iff,isUnit_iff_ne_zero,not_not] at h
  exact (polynomial_eval hn s).trans h

@[simp] theorem mem_bad : (s : Elliptic.Base) ∈ bad n ↔ ¬(model n s).IsElliptic := by
  refine ⟨?_,fun h => ⟨s,h,rfl⟩⟩
  rintro ⟨t,h,he⟩
  exact OnePoint.coe_injective he ▸ h

theorem center_bad (hn : n = 1 ∨ n = 2) : ((0:ℂ) : Elliptic.Base) ∈ bad n :=
  mem_bad.mpr (center_singular hn)

theorem infty_good (n : ℕ) : OnePoint.infty ∉ bad n := by
  rintro ⟨s,_,he⟩
  exact OnePoint.coe_ne_infty s he

end ArchimedeanHeightPairing.Weierstrass
