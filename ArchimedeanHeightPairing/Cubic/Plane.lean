module

public import ArchimedeanHeightPairing.Cubic.Uniformization
public import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Projectivization
public import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Nonsingular
public import TauCeti.Geometry.Manifold.Instances.Projectivization
import Mathlib.Tactic

/-!
# The plane cubic and its projective points
-/

public section
noncomputable section

open Set Filter Metric TauCeti WeierstrassCurve
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Cubic

variable {n k : ℕ} {s q t z w u v d : ℂ}

open scoped LinearAlgebra.Projectivization

variable {W : WeierstrassCurve ℂ}


abbrev Triple := Fin 3 → ℂ
abbrev P2 := ℙ ℂ Triple

variable {p : P2} {A B : Triple}

@[expose] def origin : P2 := Projectivization.mk ℂ ![0,1,0] (by
  intro he; simpa using congrFun he 1)

@[expose] def pair (x y : ℂ) : P2 := Projectivization.mk ℂ ![x,y,1] (by
  intro he; simpa using congrFun he 2)

/-- Total projectivization with an irrelevant value on the zero vector. -/
@[expose] def line (v : Triple) : P2 :=
  if h : v = 0 then origin else Projectivization.mk ℂ v h

theorem line_mk (h : A ≠ 0) : line A = Projectivization.mk ℂ A h := by simp [line,h]

@[simp] theorem line_rep (p : P2) : line p.rep = p := by
  rw [line_mk p.rep_ne_zero,Projectivization.mk_rep]

@[simp] theorem line_origin : line ![0,1,0] = origin := by
  rw [line_mk (by intro he; simpa using congrFun he 1)]; rfl

@[simp] theorem line_pair (x y : ℂ) : line ![x,y,1] = pair x y := by
  rw [line_mk (by intro he; simpa using congrFun he 2)]; rfl

theorem line_eq (ha : A ≠ 0) (hb : B ≠ 0) :
    line A = line B ↔ ∃ c : ℂ, c • B = A := by
  rw [line_mk ha,line_mk hb,Projectivization.mk_eq_mk_iff']

theorem line_smul (hd : d ≠ 0) (A : Triple) : line (d • A) = line A := by
  by_cases ha : A = 0
  · rw [ha,smul_zero]
  exact (line_eq (smul_ne_zero hd ha) ha).mpr ⟨d,rfl⟩

theorem pair_ne_origin (x y : ℂ) : pair x y ≠ origin := by
  rw [ne_eq,pair,origin,Projectivization.mk_eq_mk_iff']
  rintro ⟨c,h⟩
  simpa using congrFun h 2

theorem pair_inj : pair s t = pair u v ↔ s = u ∧ t = v := by
  constructor
  · rw [pair,pair,Projectivization.mk_eq_mk_iff']
    rintro ⟨c,h⟩
    have hc : c = 1 := by simpa using congrFun h 2
    rw [hc,one_smul] at h
    exact ⟨congrFun h.symm 0,congrFun h.symm 1⟩
  rintro ⟨rfl,rfl⟩
  rfl

@[expose] def On (W : WeierstrassCurve ℂ) (p : P2) :=
  W.toProjective.Equation p.rep

@[expose] def Smooth (W : WeierstrassCurve ℂ) (p : P2) :=
  W.toProjective.Nonsingular p.rep

open scoped WeierstrassCurve.Projective in
theorem rep_equiv (ha : A ≠ 0) : (line A).rep ≈ A := by
  rw [line_mk ha]
  exact (Projectivization.mk_eq_mk_iff ℂ _ _ (Projectivization.rep_ne_zero _) ha).mp
    (Projectivization.mk_rep _)

theorem on_line (ha : A ≠ 0) : On W (line A) ↔ W.toProjective.Equation A :=
  Projective.equation_of_equiv (rep_equiv ha)

theorem smooth_line (ha : A ≠ 0) : Smooth W (line A) ↔ W.toProjective.Nonsingular A :=
  Projective.nonsingular_of_equiv (rep_equiv ha)

@[simp] theorem on_pair : On W (pair u v) ↔ W.toAffine.Equation u v := by
  rw [← line_pair,on_line (by intro he; simpa using congrFun he 2),Projective.equation_some]

@[simp] theorem smooth_pair : Smooth W (pair u v) ↔ W.toAffine.Nonsingular u v := by
  rw [← line_pair,smooth_line (by intro he; simpa using congrFun he 2),Projective.nonsingular_some]

theorem Smooth.on (h : Smooth W p) : On W p := h.1

@[simp] theorem smooth_origin (W : WeierstrassCurve ℂ) : Smooth W origin := by
  rw [← line_origin,smooth_line (by intro he; simpa using congrFun he 1)]
  exact Projective.nonsingular_zero

@[simp] theorem on_origin (W : WeierstrassCurve ℂ) : On W origin := (smooth_origin W).on

theorem On.smooth [W.IsElliptic] (h : On W p) : Smooth W p :=
  (Projective.equation_iff_nonsingular_of_ne_zero (W := W) p.rep_ne_zero).mp h

@[expose] def point (P : W.toAffine.Point) : P2 :=
  (Projective.Point.fromAffine P).toProjectivization

@[simp] theorem point_zero : point (0 : W.toAffine.Point) = origin := by
  rw [point,Projective.Point.fromAffine_zero,Projective.Point.toProjectivization_zero]
  rfl

@[simp] theorem point_some (h : W.toAffine.Nonsingular u v) :
    point (.some _ _ h) = pair u v := by
  rw [point,Projective.Point.toProjectivization_fromAffine_some]
  rfl

theorem point_injective : Function.Injective (point (W := W)) := by
  intro P Q he
  exact (Projective.Point.toAffineAddEquiv W).symm.injective
    (Projective.Point.toProjectivization_injective he)

theorem smooth_iff : Smooth W p ↔ ∃ P : W.toAffine.Point, point P = p := by
  rw [Smooth,← Projective.Point.mem_range_toProjectivization_iff]
  constructor
  · rintro ⟨P,rfl⟩
    exact ⟨_,congrArg Projective.Point.toProjectivization
      ((Projective.Point.toAffineAddEquiv W).symm_apply_apply P)⟩
  rintro ⟨P,rfl⟩
  exact ⟨_,rfl⟩

theorem point_smooth (P : W.toAffine.Point) : Smooth W (point P) :=
  smooth_iff.mpr ⟨P,rfl⟩

end ArchimedeanHeightPairing.Cubic
