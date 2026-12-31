module

public import ArchimedeanHeightPairing.Cubic.Marked
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
import Mathlib.Tactic

/-!
# Transport of the complex Tate group law to the two Weierstrass families
-/

public section
noncomputable section

open Set Filter Metric TauCeti WeierstrassCurve
open scoped Topology Manifold ContDiff Classical

namespace ArchimedeanHeightPairing.Cubic

variable {n k : ℕ} {s q t z w u v d : ℂ}


variable {W : WeierstrassCurve ℂ}

/-- The covering on one fibre, with its group law and an explicit
formula on the band where the two tails converge normally. -/
structure Param (W : WeierstrassCurve ℂ) (q d : ℂ) where
  p : ℂ → W.toAffine.Point
  one : p 1 = 0
  mul : ∀ z w : ℂ, z ≠ 0 → w ≠ 0 → p (z * w) = p z + p w
  onto : ∀ x, ∃ z : ℂ, z ≠ 0 ∧ p z = x
  deck : ∀ z w : ℂ, z ≠ 0 → w ≠ 0 → (p z = p w ↔ ∃ k : ℤ, q ^ k * z = w)
  coords : ∀ z : ℂ, Band q z → z ≠ 1 →
    ∃ h : W.toAffine.Nonsingular (U W.a₁ d q z) (V W.a₁ d q z), p z = .some _ _ h

namespace Param

theorem relation (q z w : ℂˣ) :
    (Additive.ofMul (z : ℂˣ ⧸ Subgroup.zpowers q) = Additive.ofMul ↑w) ↔
      ∃ k : ℤ, (q:ℂ) ^ k * (z:ℂ) = (w:ℂ) := by
  change (z : ℂˣ ⧸ Subgroup.zpowers q) = ↑w ↔ _
  rw [QuotientGroup.eq,Subgroup.mem_zpowers_iff]
  refine exists_congr fun k => ?_
  constructor
  · intro h
    rw [← Units.val_zpow_eq_zpow_val,← Units.val_mul,h,mul_comm, mul_inv_cancel_left]
  intro h
  apply (mul_left_cancel (a := z))
  rw [mul_inv_cancel_left,mul_comm]
  exact Units.ext (by rw [Units.val_mul,Units.val_zpow_eq_zpow_val,h])

theorem of_equiv (q : ℂˣ) (e : Additive (ℂˣ ⧸ Subgroup.zpowers q) ≃+ W.toAffine.Point)
    (h : ∀ z : ℂˣ, Band (q:ℂ) (z:ℂ) → (z:ℂ) ≠ 1 →
      ∃ hp : W.toAffine.Nonsingular (U W.a₁ d q z) (V W.a₁ d q z),
        e (.ofMul ↑z) = .some _ _ hp) : Nonempty (Param W q d) := by
  let p : ℂ → W.toAffine.Point := fun z =>
    if hz : z = 0 then 0 else e (Additive.ofMul ↑(Units.mk0 z hz))
  have hp (z : ℂˣ) : p z = e (Additive.ofMul ↑z) := by simp [p,z.ne_zero]
  refine ⟨p,?_,?_,?_,?_,?_⟩
  · change p ((1:ℂˣ) : ℂ) = 0
    rw [hp]
    simp
  · intro z w hz hw
    let a := Units.mk0 z hz
    let b := Units.mk0 w hw
    change p ((a*b:ℂˣ):ℂ) = p a + p b
    rw [hp,hp,hp]
    exact map_add e (.ofMul ↑a) (.ofMul ↑b)
  · intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    obtain ⟨z,hz⟩ := QuotientGroup.mk_surjective y.toMul
    refine ⟨z,z.ne_zero,?_⟩
    rw [hp,hz]; rfl
  · intro z w hz hw
    let a := Units.mk0 z hz
    let b := Units.mk0 w hw
    change p a = p b ↔ _
    rw [hp,hp,e.injective.eq_iff]
    exact relation q a b
  intro z hz hn
  let a := Units.mk0 z hz.nz
  obtain ⟨h₁,he⟩ := h a hz hn
  exact ⟨h₁,(hp a).trans he⟩

theorem some_ext {x y x' y' : ℂ} {h : W.toAffine.Nonsingular x y}
    {h' : W.toAffine.Nonsingular x' y'} (hx : x = x') (hy : y = y') :
    Affine.Point.some _ _ h = .some _ _ h' := by subst x'; subst y'; rfl

theorem exists_of_match (hm : Match W q d) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (hq : q ≠ 0) (ht : ‖q‖ < 1) : Nonempty (Param W q d) := by
  obtain ⟨τ,hτ⟩ := (TauCeti.UpperHalfPlane.exists_qParam_eq_iff one_pos).mpr ⟨hq,ht⟩
  let a := Units.mk0 q hq
  have he : (a:ℂ) = Complex.exp (2 * Real.pi * Complex.I * (τ:ℂ)) :=
    hτ.symm.trans (Tate.nome_eq _)
  let c := change W.a₁ hm.nz
  have hc : complexTateCurve a = c • W := (hm.curve h₂ h₃).symm
  let e := _root_.UpperHalfPlane.complexTateUniformization τ he
  let b := AddEquiv.cast (M := fun V : WeierstrassCurve ℂ => V.toAffine.Point) hc
  apply of_equiv a ((e.trans b).trans (Affine.Point.addEquivVariableChange W c))
  intro z hz hz'
  have hn := Band.not_period hz hz'
  have hh := nonsingular_complexTateCurve a z ht hn
  refine ⟨hm.coordinates h₂ h₃ hz hq hz',?_⟩
  simp only [AddEquiv.trans_apply,e,b,
    _root_.UpperHalfPlane.complexTateUniformization_mk_of_notMem_zpowers τ he hn hh,
    AddEquiv.cast_apply,Affine.Point.cast_some hc,Affine.Point.coe_addEquivVariableChange,
    Affine.Point.equivVariableChange_some]
  have hx := X_eq a z ht
  have hy := Y_eq a z ht
  refine some_ext ?_ ?_
  · change d ^ 2 * tateUniformizationX a z + shift W.a₁ d = U W.a₁ d a z
    rw [U,hx]
  change d ^ 3 * tateUniformizationY a z + d ^ 2 * ((d - W.a₁) / 2) *
    tateUniformizationX a z + -(W.a₁ * shift W.a₁ d) / 2 = V W.a₁ d a z
  rw [V,hx,hy]

variable (R : Param W q d)

theorem deck_action (hq : q ≠ 0) (hz : z ≠ 0) (k : ℤ) : R.p (q ^ k * z) = R.p z :=
  ((R.deck z _ hz (mul_ne_zero (zpow_ne_zero _ hq) hz)).mpr ⟨k,rfl⟩).symm

end Param
end ArchimedeanHeightPairing.Cubic
