module

public import ArchimedeanHeightPairing.Weierstrass.Closed
import Mathlib.Tactic

/-!
# The projective Weierstrass surface with the double point resolved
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


theorem arrow_base (n : ℕ) (b : Fin 2) (p : P2) (hs : s ≠ 0) :
    arrow n b s p.rep ≠ 0 := by
  by_cases h : exceptional n b
  · intro he
    rw [arrow,ite_eq_left h] at he
    apply p.rep_ne_zero
    ext i
    fin_cases i
    · exact congrFun he 0
    · exact congrFun he 1
    · exact (mul_eq_zero_iff_left hs).mp (congrFun he 2)
  rw [arrow,ite_eq_right h]
  exact p.rep_ne_zero

theorem infty_iff : (s,p,e) ∈ resolved n 1 ↔ On (opposite n s) p ∧ e = p :=
  ordinary (by simp [exceptional])

/-- The weighted plane cubics differ by the twelfth power on the overlap. -/
theorem on_change (hn : n = 1 ∨ n = 2) (hs : s ≠ 0) :
    On (opposite n s⁻¹) (act Scroll.weight s⁻¹ p) ↔ On (model n s) p := by
  rw [act,on_line (scale_ne (inv_ne_zero hs) p.rep_ne_zero),On,
    Projective.equation_iff,Projective.equation_iff,← mul_eq_zero_iff_left
    (pow_ne_zero 12 hs)]
  apply iff_of_eq
  congr 1
  rcases hn with rfl | rfl <;>
    norm_num [opposite,model,ArchimedeanHeightPairing.Cubic.normal,scale,Scroll.weight] <;> field_simp

theorem direction_change (n : ℕ) (p : P2) (hs : s ≠ 0) :
    act (secondWeight n) s⁻¹ (direction n 0 s p) = act Scroll.weight s⁻¹ p := by
  rw [direction,act_line _ _ (arrow_base _ _ _ hs),act]
  congr 1
  ext i
  by_cases h : n = 2 <;> fin_cases i <;> simp [scale,secondWeight,arrow,Scroll.weight,exceptional,h,hs]

theorem overlap_iff (hn : n = 1 ∨ n = 2) (hx : x.1 ≠ 0) :
    change n x ∈ resolved n 1 ↔ x ∈ resolved n 0 := by
  obtain ⟨s,p,e⟩ := x
  change s ≠ 0 at hx
  rw [Scroll.change,infty_iff,graph (arrow_base n 0 p hx),W_finite]
  simp only [on_change hn hx]
  apply and_congr_right'
  rw [←direction_change n p hx]
  refine ⟨fun h => ?_,congrArg _⟩
  have he := congrArg (act (secondWeight n) (s⁻¹)⁻¹) h
  rwa [act_act (inv_ne_zero hx),act_act (inv_ne_zero hx)] at he

@[expose] def data (hn : n = 1 ∨ n = 2) : Scroll.Data n where
  patch := resolved n
  overlap := by
    intro b d h x hx hy
    fin_cases b <;> fin_cases d
    · exact (h rfl).elim
    · apply (overlap_iff hn (x := change n x) (inv_ne_zero hx)).mp
      rw [involution n hx]
      exact hy
    · exact (overlap_iff hn hx).mpr hy
    · exact (h rfl).elim

abbrev Surface (hn : n = 1 ∨ n = 2) := (data hn).points

theorem compact (hn : n = 1 ∨ n = 2) : IsCompact (Surface hn) :=
  (data hn).compact (closed n)

end ArchimedeanHeightPairing.Weierstrass
