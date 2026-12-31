module

public import ArchimedeanHeightPairing.Weierstrass.Germs
import Mathlib.Tactic

/-!
# The centre of the blowup and its exceptional conic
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

open Hypersurface ArchimedeanHeightPairing.NonHolder.AppendixC.BlowupI2
variable {q : Three}


theorem at_infinity {C : WeierstrassCurve ℂ} (h : On C p) (hz : p.rep 2 = 0) :
    p = origin := by
  have hu : p.rep 0 = 0 :=
    (pow_eq_zero_iff (by decide : (3:ℕ) ≠ 0)).mp
      ((Projective.equation_of_Z_eq_zero hz).mp h)
  have he : p.rep = p.rep 1 • ![0,1,0] := by
    ext i
    fin_cases i <;> simp [hu,hz]
  have hv : p.rep 1 ≠ 0 := by
    intro h'
    exact p.rep_ne_zero (he.trans (by rw [h',zero_smul]))
  exact (line_rep p).symm.trans (by rw [he,line_smul hv,line_origin])

theorem options {C : WeierstrassCurve ℂ} (h : On C p) :
    p = origin ∨ ∃ u v, p = pair u v := by
  by_cases hz : p.rep 2 = 0
  · exact Or.inl (at_infinity h hz)
  exact Or.inr ⟨_,_,(pair_of_last hz).symm⟩

theorem origin_middle : origin.rep 1 ≠ 0 := by
  rw [←line_origin,line_coord (pole_ne 0 0)]
  simp

theorem origin_vec : vec origin 1 = ![0,1,0] := by
  rw [←line_origin]
  exact pole_vec 0 0

theorem arrow_line (hA : A ≠ 0) :
    arrow n b s (line A).rep = 0 ↔ arrow n b s A = 0 := by
  obtain ⟨c,hc,he⟩ := Scroll.rep_multiple hA (line_mk hA)
  rw [he,arrow_smul,smul_eq_zero,or_iff_right hc]

theorem arrow_zero :
    arrow n b s p.rep = 0 ↔ exceptional n b ∧ s = 0 ∧ p = pair 0 0 := by
  constructor
  · intro he
    have hh : exceptional n b := by
      by_contra h
      rw [arrow,ite_eq_right h] at he
      exact p.rep_ne_zero he
    have hs : s = 0 := by
      by_contra hn
      exact arrow_base n b p hn he
    have hv : p.rep 0 = 0 ∧ p.rep 1 = 0 := by
      rw [arrow,ite_eq_left hh] at he
      exact ⟨congrFun he 0,congrFun he 1⟩
    have hz : p.rep 2 ≠ 0 := by
      intro hz
      apply p.rep_ne_zero
      ext i
      fin_cases i <;> simp [hv.1,hv.2,hz]
    exact ⟨hh,hs,(pair_of_last hz).symm.trans (by simp [vec_apply,hv.1,hv.2])⟩
  rintro ⟨hh,rfl,rfl⟩
  rw [←line_pair,arrow_line (by intro he; simpa using congrFun he 2),arrow,ite_eq_left hh]
  ext i
  fin_cases i <;> simp

theorem arrow_origin (n : ℕ) (b : Fin 2) (s : ℂ) : arrow n b s origin.rep ≠ 0 :=
  fun h => pair_ne_origin _ _ (arrow_zero.mp h).2.2.symm

theorem smooth_away (h : Smooth (W n b s) p) : arrow n b s p.rep ≠ 0 := by
  intro he
  obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := arrow_zero.mp he
  rw [smooth_pair,Affine.nonsingular_zero] at h
  simp [W,model,ArchimedeanHeightPairing.Cubic.normal] at h

@[expose] def conic : Set P2 :=
  {e | e.rep 1 ^ 2 + e.rep 0 * e.rep 1 = 2 * e.rep 2 ^ 2}

theorem exceptional_iff : ((0:ℂ),pair 0 0,e) ∈ resolved 2 0 ↔ e ∈ conic := by
  change equations 2 0 0 (pair 0 0).rep e.rep ↔ _
  have h := arrow_zero.mpr (show exceptional 2 0 ∧ (0:ℂ) = 0 ∧ pair 0 0 = pair 0 0 from
    ⟨⟨rfl,rfl⟩,rfl,rfl⟩)
  rw [equations,h,and_iff_right (show ∃ r : ℂ, r • e.rep = 0 from ⟨0,zero_smul _ _⟩)]
  have ht := strict_smul 2 0 0 ((pair 0 0).rep 2)⁻¹ 1 (pair 0 0).rep e.rep
  rw [one_smul,one_pow,mul_one,← show vec (pair 0 0) 2 =
    ((pair 0 0).rep 2)⁻¹ • (pair 0 0).rep from rfl,pair_vec] at ht
  rw [← mul_eq_zero_iff_left (inv_ne_zero (pair_last 0 0)),← ht]
  simp [conic,strict,coeff,exceptional,W,model,ArchimedeanHeightPairing.Cubic.normal]
  ring_nf
  rw [sub_eq_zero]

theorem conic_cover (h : e ∈ conic) : e.rep 2 ≠ 0 ∨ e.rep 0 ≠ 0 := by
  by_contra! hn
  have hm : e.rep 1 = 0 := by
    simpa [conic,hn.1,hn.2] using h
  apply e.rep_ne_zero
  ext i
  fin_cases i <;> simp [hn.1,hn.2,hm]

end ArchimedeanHeightPairing.Weierstrass
