module

public import ArchimedeanHeightPairing.Shift.Graph
import Mathlib.Tactic

/-!
# The secant formula after cancellation of the exceptional parameter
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

namespace Sign


variable {r : ℂ}

@[expose] def chord (δ : Sign) (r : ℂ) (A : Triple) :=
  (2 * δ.slope + δ.sign * (r*A 2)^6 - r*A 1) / (2-r*A 0)

/-- Divided difference of the slope, regular at `r = 0`. -/
@[expose] def tilt (δ : Sign) (r : ℂ) (A : Triple) :=
  (δ.sign * r^5 * A 2^6 - A 1 + δ.slope * A 0) / (2-r*A 0)

@[expose] def output (δ : Sign) (r : ℂ) (A : Triple) : Triple :=
  let l := δ.chord r A
  let a := (l+δ.slope+1) * δ.tilt r A - A 0
  ![a,-(l+1)*a + l*A 0 - A 1,A 2]

theorem slope_eq (δ : Sign) : δ.slope ^ 2 + δ.slope = 2 := by cases δ <;> norm_num [slope]

theorem chord_eq (δ : Sign) (h : 2-r*A 0 ≠ 0) :
    δ.chord r A - δ.slope = r * δ.tilt r A := by
  unfold chord tilt
  field_simp
  ring

theorem output_x (δ : Sign) (h : 2-r*A 0 ≠ 0) :
    r * δ.output r A 0 = (δ.chord r A)^2 + δ.chord r A - r*A 0 - 2 := by
  change r * ((δ.chord r A + δ.slope + 1) * δ.tilt r A - A 0) = _
  linear_combination -(δ.chord r A+δ.slope+1) * δ.chord_eq h - δ.slope_eq

theorem output_y (δ : Sign) (r : ℂ) (A : Triple) :
    r * δ.output r A 1 =
      -(δ.chord r A * (r * δ.output r A 0 - r*A 0) + r*A 1) - r * δ.output r A 0 := by
  change r * (-(δ.chord r A+1) * δ.output r A 0 + δ.chord r A*A 0 - A 1) = _
  ring

theorem output_forward (A : Triple) :
    forward.output 0 A = ![2*A 0 + (3/2)*A 1,A 1/2,A 2] := by
  ext i
  fin_cases i <;> simp [output,chord,tilt,slope] <;> ring

theorem output_backward (A : Triple) :
    backward.output 0 A = ![A 0/2 - (3/2)*A 1,2*A 1,A 2] := by
  ext i
  fin_cases i <;> simp [output,chord,tilt,slope] <;> ring

theorem output_inverse (δ : Sign) (A : Triple) : δ.flip.output 0 (δ.output 0 A) = A := by
  cases δ <;> ext i <;> fin_cases i <;> simp [flip,output_forward,output_backward] <;> ring

theorem output_ne (δ : Sign) (hA : A ≠ 0) : δ.output 0 A ≠ 0 := by
  intro he
  apply hA
  rw [←δ.output_inverse A,he]
  ext i
  fin_cases i <;> simp [output,tilt]

theorem direction_pair (s u v : ℂ) : direction 2 0 s (pair u v) = line ![u,v,s] := by
  have hn : ![u,v,1] ≠ (0 : Triple) := by intro he; simpa using congrFun he 2
  obtain ⟨c,hc,he⟩ := rep_multiple hn (line_mk hn)
  rw [←line_pair,direction,he,arrow_smul,line_smul hc]
  simp [arrow,exceptional]

theorem direction_output (δ : Sign) (hr : r ≠ 0) (A : Triple) :
    direction 2 0 (r*A 2) (pair (r*δ.output r A 0) (r*δ.output r A 1)) =
      line (δ.output r A) := by
  rw [direction_pair,show ![r*δ.output r A 0,r*δ.output r A 1,r*A 2] = r • δ.output r A by
    ext i; fin_cases i <;> rfl,line_smul hr]

theorem secant (δ : Sign) (h : 2-r*A 0 ≠ 0)
    {a c : (model 2 (r*A 2)).toAffine.Point}
    (ha : point a = δ.sectionPoint 0 (r*A 2)) (hc : point c = pair (r*A 0) (r*A 1)) :
    point (a+c) = pair (r*δ.output r A 0) (r*δ.output r A 1) := by
  have hs := (δ.smooth (n := 2) (Or.inr rfl) (r*A 2))
  have hv := smooth_pair.mp (hc ▸ point_smooth c :
    Smooth (model 2 (r*A 2)) (pair (r*A 0) (r*A 1)))
  have ea : a = .some _ _ hs := point_injective (ha.trans (point_some hs).symm)
  have ec : c = .some _ _ hv := point_injective (hc.trans (point_some hv).symm)
  have hn : r*A 0 ≠ 2 := Ne.symm (sub_ne_zero.mp h)
  rw [ea,ec,add_comm,Affine.Point.add_some (fun he => hn he.1),point_some]
  have hl : (model 2 (r*A 2)).toAffine.slope (r*A 0) 2 (r*A 1) (δ.second 0 (r*A 2)) =
      δ.chord r A := by
    rw [Affine.slope_of_X_ne hn]
    change (r*A 1 - (2*δ.slope + δ.sign*(r*A 2)^6))/(r*A 0 - 2) = _
    rw [←neg_div_neg_eq,neg_sub,neg_sub]
    rfl
  have hx : (model 2 (r*A 2)).toAffine.addX (r*A 0) 2 (δ.chord r A) = r*δ.output r A 0 := by
    simp [Affine.addX,model,ArchimedeanHeightPairing.Cubic.normal,δ.output_x h]
  apply pair_inj.mpr
  constructor
  · rw [hl,hx]
  · rw [hl,Affine.addY,Affine.negAddY,hx,Affine.negY,δ.output_y]
    simp [model,ArchimedeanHeightPairing.Cubic.normal]

end Sign

end ArchimedeanHeightPairing.Shift
