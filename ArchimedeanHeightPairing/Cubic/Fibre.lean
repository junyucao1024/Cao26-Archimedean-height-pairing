module

public import ArchimedeanHeightPairing.Cubic.Plane
import Mathlib.Tactic

/-!
# The projective uniformizing map and its values on the central component
-/

public section
noncomputable section

open Set Filter Metric TauCeti WeierstrassCurve
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Cubic

variable {n k : ℕ} {s q t z w u v d : ℂ}

open scoped LinearAlgebra.Projectivization

variable {W : WeierstrassCurve ℂ}


/-- Homogeneous change of coordinates. -/
@[expose] def transform (a d : ℂ) (p : Triple) : Triple :=
  ![d^2 * p 0 + shift a d * p 2,
    d^3 * p 1 + d^2 * ((d-a)/2) * p 0 + (-(a * shift a d) / 2) * p 2, p 2]

@[expose] def triple (a d q z : ℂ) := transform a d (xyz q z)

theorem triple_one (a d q : ℂ) : triple a d q 1 = ![0,d^3,0] := by
  simp [triple,transform]

theorem triple_affine (a d q : ℂ) (hz : z ≠ 1) :
    triple a d q z = (1-z)^3 • ![U a d q z,V a d q z,1] := by
  rw [triple,xyz_affine hz]
  ext i
  fin_cases i <;> simp [transform,U,V] <;> ring

theorem triple_ne (a q z : ℂ) (hd : d ≠ 0) : triple a d q z ≠ 0 := by
  by_cases hz : z = 1
  · intro he
    rw [hz,triple_one] at he
    exact pow_ne_zero 3 hd (congrFun he 1)
  rw [triple_affine _ _ _ hz]
  exact smul_ne_zero (pow_ne_zero 3 (sub_ne_zero.mpr (Ne.symm hz)))
    (by intro h; simpa using congrFun h 2)

theorem triple_origin (a q : ℂ) (hd : d ≠ 0) : line (triple a d q 1) = origin := by
  rw [triple_one,← line_origin,← line_smul (pow_ne_zero 3 hd) ![0,1,0]]
  simp

theorem triple_pair (a d q : ℂ) (hz : z ≠ 1) :
    line (triple a d q z) = pair (U a d q z) (V a d q z) := by
  rw [triple_affine _ _ _ hz,line_smul (pow_ne_zero 3 (sub_ne_zero.mpr hz.symm)),line_pair]

/-- Identity component of the smooth part of the nodal cubic. -/
@[expose] def central (z : ℂ) : P2 := line (triple 1 1 0 z)

@[simp] theorem central_one : central 1 = origin := triple_origin 1 0 one_ne_zero

theorem central_pair (hz : z ≠ 1) : central z = pair (z / (1-z)^2) (z^2 / (1-z)^3) := by
  rw [central,triple_pair _ _ _ hz,U_zero,V_zero]

theorem central_ratio (hz : z ≠ 0) (hw : z ≠ 1) :
    (z^2 / (1-z)^3) / (z / (1-z)^2 + z^2 / (1-z)^3) = z := by
  have hn := sub_ne_zero.mpr hw.symm
  have he : z / (1-z)^2 + z^2 / (1-z)^3 = z / (1-z)^3 := by field_simp; ring
  rw [he]
  field_simp

theorem central_injective (hz : z ≠ 0) (hw : w ≠ 0) (he : central z = central w) : z = w := by
  by_cases hz' : z = 1
  · rw [hz',central_one] at he
    by_cases hw' : w = 1
    · exact hz'.trans hw'.symm
    rw [central_pair hw'] at he
    exact (pair_ne_origin _ _ he.symm).elim
  rw [central_pair hz'] at he
  by_cases hw' : w = 1
  · rw [hw',central_one] at he
    exact (pair_ne_origin _ _ he).elim
  rw [central_pair hw',pair_inj] at he
  exact (central_ratio hz hz').symm.trans ((congrArg₂ (fun a b : ℂ => b / (a+b))
    he.1 he.2).trans (central_ratio hw hw'))

theorem central_smooth (hn : 1 ≤ n) (hz : z ≠ 0) : Smooth (model n 0) (central z) := by
  by_cases hw : z = 1
  · rw [hw,central_one]; exact smooth_origin _
  have hs := sub_ne_zero.mpr (Ne.symm hw)
  rw [central_pair hw,smooth_pair,Affine.nonsingular_iff']
  simp only [model,normal,zero_pow (Nat.ne_of_gt hn),zero_pow (by decide : 6 ≠ 0),
    zero_pow (by decide : 12 ≠ 0),mul_zero,zero_mul,add_zero,sub_zero,one_mul]
  constructor
  · rw [Affine.equation_iff]
    simp only [zero_mul,add_zero,one_mul,neg_zero]
    field_simp
    ring
  by_contra! h
  have hu := h.1
  have hv := h.2
  field_simp at hu hv
  grind

namespace Param

variable (R : Param W q d)

@[expose] def image (z : ℂ) := point (R.p z)

theorem on (z : ℂ) : On W (R.image z) := (point_smooth _).on

theorem represents (hd : d ≠ 0) (hz : Band q z) :
    R.image z = line (triple W.a₁ d q z) := by
  by_cases h : z = 1
  · rw [h,image,R.one,point_zero,triple_origin _ _ hd]
  obtain ⟨hp,he⟩ := R.coords z hz h
  rw [image,he,point_some,triple_pair _ _ _ h]

theorem surj [W.IsElliptic] {p : P2} (hp : On W p) : ∃ z : ℂ, z ≠ 0 ∧ R.image z = p := by
  obtain ⟨x,hx⟩ := smooth_iff.mp hp.smooth
  obtain ⟨z,hz,he⟩ := R.onto x
  exact ⟨z,hz,(congrArg point he).trans hx⟩

theorem periods (hz : z ≠ 0) (hw : w ≠ 0) :
    R.image z = R.image w ↔ ∃ k : ℤ, q ^ k * z = w :=
  point_injective.eq_iff.trans (R.deck z w hz hw)

end Param

end ArchimedeanHeightPairing.Cubic
