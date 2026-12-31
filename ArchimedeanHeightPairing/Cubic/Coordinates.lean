module

public import ArchimedeanHeightPairing.Cubic.Tail
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Coordinates
import Mathlib.Tactic

/-!
# Tate coordinates on a family, including the identity and the central fibre
-/

public section
noncomputable section

open Set Filter Metric TauCeti WeierstrassCurve
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Cubic

variable {n k : ℕ} {s q t z w u v d : ℂ}


@[expose] def hX (q z : ℂ) := tail 0 2 q z + tail 0 2 q z⁻¹ - 2 * divisorSumAt 1 q

@[expose] def hY (q z : ℂ) := tail 1 3 q z - tail 0 3 q z⁻¹ + divisorSumAt 1 q

@[expose] def X (q z : ℂ) := z / (1-z)^2 + hX q z

@[expose] def Y (q z : ℂ) := z^2 / (1-z)^3 + hY q z

/-- The triple is defined even at z = 1 and q = 0. -/
@[expose] def xyz (q z : ℂ) : Fin 3 → ℂ :=
  ![z * (1-z) + (1-z)^3 * hX q z, z^2 + (1-z)^3 * hY q z, (1-z)^3]

theorem X_eq (q z : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) :
    X q z = tateUniformizationX q z := by
  rw [tateUniformizationX_eq_tsum_nat q hq z]
  simp only [X,hX,tail,Nat.zero_add,pow_one]
  ring

theorem Y_eq (q z : ℂˣ) (hq : ‖(q : ℂ)‖ < 1) :
    Y q z = tateUniformizationY q z := by
  rw [tateUniformizationY_eq_tsum_nat q hq z]
  simp only [Y,hY,tail,Nat.zero_add,pow_one,neg_div,tsum_neg]
  ring

@[simp] theorem X_zero (z : ℂ) : X 0 z = z / (1-z)^2 := by simp [X,hX]
@[simp] theorem Y_zero (z : ℂ) : Y 0 z = z^2 / (1-z)^3 := by simp [Y,hY]

@[simp] theorem xyz_zero (z : ℂ) : xyz 0 z = ![z * (1-z), z ^ 2, (1-z)^3] := by
  simp [xyz,hX,hY]

@[simp] theorem xyz_one (q : ℂ) : xyz q 1 = ![0,1,0] := by simp [xyz]

theorem xyz_ne (q z : ℂ) : xyz q z ≠ 0 := by
  by_cases h : z = 1
  · intro he
    simpa [h] using congrFun he 1
  intro he
  exact pow_ne_zero 3 (sub_ne_zero.mpr (Ne.symm h)) (congrFun he 2)

theorem xyz_affine (hz : z ≠ 1) (q : ℂ) :
    xyz q z = (1-z)^3 • ![X q z,Y q z,1] := by
  have hn := sub_ne_zero.mpr hz.symm
  funext i
  fin_cases i <;> simp [xyz,X,Y] <;> field_simp

namespace Band

variable (h : Band q z)

include h

theorem analytic_hX : AnalyticAt ℂ (fun x : Plane => hX x.1 x.2) (q,z) :=
  ((analytic_tail h.small h.plus 0 2).add (h.tail_inv 0 2)).sub
    (analyticAt_const.mul ((sum_analytic 1 h.small).comp (f := Prod.fst)
      (x := (q,z)) analyticAt_fst))

theorem analytic_hY : AnalyticAt ℂ (fun x : Plane => hY x.1 x.2) (q,z) :=
  ((analytic_tail h.small h.plus 1 3).sub (h.tail_inv 0 3)).add
    ((sum_analytic 1 h.small).comp (f := Prod.fst) (x := (q,z)) analyticAt_fst)

theorem analytic_X (hz : z ≠ 1) : AnalyticAt ℂ (fun x : Plane => X x.1 x.2) (q,z) := by
  have hn : 1 - (q,z).2 ≠ 0 := sub_ne_zero.mpr hz.symm
  exact (analyticAt_snd.div ((analyticAt_const.sub analyticAt_snd).pow 2)
    (pow_ne_zero _ hn)).add h.analytic_hX

theorem analytic_Y (hz : z ≠ 1) : AnalyticAt ℂ (fun x : Plane => Y x.1 x.2) (q,z) := by
  have hn : 1 - (q,z).2 ≠ 0 := sub_ne_zero.mpr hz.symm
  exact ((analyticAt_snd.pow 2).div ((analyticAt_const.sub analyticAt_snd).pow 3)
    (pow_ne_zero _ hn)).add h.analytic_hY

theorem analytic_xyz : AnalyticAt ℂ (fun x : Plane => xyz x.1 x.2) (q,z) := by
  have ha := h.analytic_hX
  have hb := h.analytic_hY
  apply analyticAt_pi_iff.mpr
  intro i
  have hz : AnalyticAt ℂ (fun x : Plane => x.2) (q,z) := analyticAt_snd
  have hc : AnalyticAt ℂ (fun x : Plane => 1 - x.2) (q,z) := analyticAt_const.sub hz
  fin_cases i
  · exact (hz.mul hc).add ((hc.pow 3).mul ha)
  · exact (hz.pow 2).add ((hc.pow 3).mul hb)
  · exact hc.pow 3

end Band

end ArchimedeanHeightPairing.Cubic
