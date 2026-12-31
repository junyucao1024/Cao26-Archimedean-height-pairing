module

public import ArchimedeanHeightPairing.Shift.Section
import Mathlib.Tactic

/-!
# Transport of the group law to the chart at infinity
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


variable {hn : n = 1 ∨ n = 2} {δ : Sign}


@[expose] def dilation (hs : s ≠ 0) : VariableChange ℂ :=
  ⟨Units.mk0 (s⁻¹ ^ 2) (pow_ne_zero _ (inv_ne_zero hs)),0,0,0⟩

theorem model_eq (hn : n = 1 ∨ n = 2) (hs : s ≠ 0) :
    model n s = dilation hs • opposite n s⁻¹ := by
  rcases hn with rfl|rfl <;> ext <;>
    norm_num [dilation,variableChange_a₁,variableChange_a₂,variableChange_a₃,
      variableChange_a₄,variableChange_a₆,opposite,model,ArchimedeanHeightPairing.Cubic.normal] <;> field_simp

@[expose] def transport (hn : n = 1 ∨ n = 2) (hs : s ≠ 0) :
    (model n s).toAffine.Point ≃+ (opposite n s⁻¹).toAffine.Point :=
  (AddEquiv.cast (M := fun C : WeierstrassCurve ℂ => C.toAffine.Point)
    (model_eq hn hs)).trans (Affine.Point.addEquivVariableChange _ _)

theorem act_origin (hs : s ≠ 0) : act Scroll.weight s origin = origin := by
  rw [←line_origin,act_line _ _ (pole_ne 0 0)]
  have h : scale Scroll.weight s ![0,1,0] = (s ^ 6) • ![0,1,0] := by
    ext i
    fin_cases i <;> simp [scale,Scroll.weight]
  rw [h,line_smul (pow_ne_zero 6 hs)]

theorem act_pair (s u v : ℂ) :
    act Scroll.weight s (pair u v) = pair (s^4 * u) (s^6 * v) := by
  rw [←line_pair,act_line _ _ (by intro he; simpa using congrFun he 2),←line_pair]
  congr 1
  ext i
  fin_cases i <;> simp [scale,Scroll.weight]

theorem point_transport (hn : n = 1 ∨ n = 2) (hs : s ≠ 0)
    (a : (model n s).toAffine.Point) :
    point (transport hn hs a) = act Scroll.weight s⁻¹ (point a) := by
  cases a with
  | zero =>
    change point (transport hn hs 0) = act Scroll.weight s⁻¹ (point (0 : (model n s).toAffine.Point))
    rw [map_zero,point_zero,point_zero,act_origin (inv_ne_zero hs)]
  | some x y h =>
    simp only [transport,AddEquiv.trans_apply,AddEquiv.cast_apply,Affine.Point.cast_some (model_eq hn hs),
      Affine.Point.coe_addEquivVariableChange,Affine.Point.equivVariableChange_some,point_some,act_pair]
    congr 1 <;> simp only [dilation,Units.val_mk0] <;> ring

theorem Sign.transport_marked (δ : Sign) (hn : n = 1 ∨ n = 2) (hs : s ≠ 0) :
    point (transport hn hs (δ.marked hn s)) = δ.sectionPoint 1 s⁻¹ := by
  rw [point_transport,Sign.point_marked,Sign.sectionPoint,act_pair,Sign.sectionPoint]
  norm_num [Sign.first,Sign.second]
  congr 1 <;> field_simp

theorem weighted_direction (n : ℕ) (p : P2) (hs : s ≠ 0) :
    Scroll.change n (s,p,direction n 0 s p) =
      (s⁻¹,act Scroll.weight s⁻¹ p,act Scroll.weight s⁻¹ p) := by
  simp only [Scroll.change,direction_change _ _ hs]

theorem up_finite (hn : n = 1 ∨ n = 2) (s : ℂ) (a : (model n s).toAffine.Point) :
    (up hn 0 s (point a)).val =
      embed n 0 s (point a) (direction n 0 s (point a)) := by
  rw [up_eq hn (b := 0) (point_smooth a)]
  rfl

theorem up_infinite (hn : n = 1 ∨ n = 2) (hs : s ≠ 0) (a : (model n s).toAffine.Point) :
    (up hn 0 s (point a)).val = embed n 1 s⁻¹ (point (transport hn hs a))
      (point (transport hn hs a)) := by
  rw [up_finite,point_transport]
  have h := chart_change n (x := (s,point a,direction n 0 s (point a))) hs
  rw [weighted_direction _ _ hs] at h
  exact h.symm

end ArchimedeanHeightPairing.Shift
