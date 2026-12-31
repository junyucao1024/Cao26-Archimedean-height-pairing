module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Tactic

/-!
# The Hodge action on the primitive quotient of an elliptic K3

Use a real hyperbolic plane spanned by the fibre and an isotropic
dual of type (1,1). Its orthogonal complement has signature (2,18),
with the positive two-plane given by the real and imaginary parts
of the holomorphic volume form.
-/

public section
noncomputable section

open Set Filter Metric
open scoped RealInnerProductSpace Classical

namespace ArchimedeanHeightPairing.Hodge

abbrev Negative := EuclideanSpace ℝ (Fin 18)
abbrev Period := EuclideanSpace ℝ (Fin 2)
abbrev Primitive := Negative × Period
abbrev Space := ℝ × ℝ × Primitive

@[expose] def fibre : Space := (1,0,0)
@[expose] def dual : Space := (0,1,0)
@[expose] def lift (v : Primitive) : Space := (0,0,v)
@[expose] def degree (x : Space) := x.2.1
@[expose] def middle (x : Space) := x.2.2
@[expose] def type11 (x : Space) : Prop := x.2.2.2 = 0
@[expose] def pairing (v w : Primitive) := ⟪v.2, w.2⟫ - ⟪v.1, w.1⟫
@[expose] def cup (x y : Space) :=
  x.1 * degree y + degree x * y.1 + pairing (middle x) (middle y)

theorem cup_fibre (x : Space) : cup x fibre = degree x := by
  simp [cup, degree, middle, pairing, fibre]

theorem decompose (x : Space) :
    x = x.1 • fibre + degree x • dual + lift (middle x) := by
  rcases x with ⟨a,b,v⟩
  simp [fibre, dual, degree, lift, middle, Prod.smul_mk, Prod.mk_add_mk]

theorem primitive (x : Space) (h : degree x = 0) :
    x = x.1 • fibre + lift (middle x) := by
  simpa only [h, zero_smul, add_zero] using decompose x

theorem negative_sq (v : Primitive) (h : v.2 = 0) :
    pairing v v = -(‖v.1‖ ^ 2) := by simp [pairing, h]

theorem positive_sq (v : Primitive) (h : v.1 = 0) :
    pairing v v = ‖v.2‖ ^ 2 := by simp [pairing, h]

variable {G : Type*} [Group G]

/-- A marking adapted to a primitive isotropic fibre. The last twenty
coordinates are real orthonormal coordinates, so we keep the integral
basis of the quotient separately. No rationality of the period plane
is required. -/
structure Action (G : Type*) [Group G] where
  R : G →* (Space ≃ₗ[ℝ] Space)
  fixed : ∀ g, R g fibre = fibre
  isometry : ∀ g x y, cup (R g x) (R g y) = cup x y
  hodge : ∀ g x, type11 x → type11 (R g x)
  lattice : Module.Basis (Fin 20) ℝ Primitive
  integral : ∀ g i, middle (R g (lift (lattice i))) ∈ Submodule.span ℤ (range lattice)

namespace Action

variable (A : Action G)

theorem degree_invariant (g : G) (x : Space) : degree (A.R g x) = degree x := by
  simpa only [A.fixed, cup_fibre] using A.isometry g x fibre

@[expose] def part (g : G) : Primitive →ₗ[ℝ] Primitive where
  toFun v := middle (A.R g (lift v))
  map_add' x y := by
    have h : lift (x + y) = lift x + lift y := by simp [lift, Prod.mk_add_mk]
    rw [h, map_add]
    rfl
  map_smul' r v := by
    have h : lift (r • v) = r • lift v := by simp [lift, Prod.smul_mk]
    rw [h, map_smul]
    rfl

theorem project (g : G) (x : Space) (h : degree x = 0) :
    middle (A.R g x) = A.part g (middle x) := by
  conv_lhs => rw [primitive x h, map_add, map_smul, A.fixed]
  simp [part, middle, fibre]

theorem part_mul (g k : G) (v : Primitive) :
    A.part (g * k) v = A.part g (A.part k v) := by
  change middle (A.R (g * k) (lift v)) = _
  rw [map_mul, mul_apply_eq_comp, A.project g _ ((A.degree_invariant k _).trans rfl)]
  rfl

theorem part_one (v : Primitive) : A.part 1 v = v := by
  change middle (A.R 1 (lift v)) = _
  rw [map_one]
  rfl

@[expose] def rep : G →* (Primitive ≃ₗ[ℝ] Primitive) where
  toFun g := {
    toLinearMap := A.part g
    invFun := A.part g⁻¹
    left_inv v := by change A.part g⁻¹ (A.part g v) = v; rw [← A.part_mul, inv_mul_cancel, A.part_one]
    right_inv v := by change A.part g (A.part g⁻¹ v) = v; rw [← A.part_mul, mul_inv_cancel, A.part_one] }
  map_one' := LinearEquiv.ext A.part_one
  map_mul' g k := LinearEquiv.ext (A.part_mul g k)

theorem rep_apply (g : G) (v : Primitive) :
    A.rep g v = middle (A.R g (lift v)) := rfl

theorem preserves (g : G) (v w : Primitive) :
    pairing (A.rep g v) (A.rep g w) = pairing v w := by
  have h := A.isometry g (lift v) (lift w)
  rw [cup, cup, A.degree_invariant, A.degree_invariant] at h
  simpa [rep_apply, lift, degree, middle] using h

theorem negative (g : G) {v : Primitive} (h : v.2 = 0) : (A.rep g v).2 = 0 :=
  A.hodge g (lift v) h

theorem positive (g : G) {v : Primitive} (h : v.1 = 0) : (A.rep g v).1 = 0 := by
  let w : Primitive := ((A.rep g v).1, 0)
  have hn : (A.rep g⁻¹ w).2 = 0 := A.negative _ rfl
  have e := A.preserves g v (A.rep g⁻¹ w)
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one] at e
  change pairing (A.rep g v) w = pairing v (A.rep g⁻¹ w) at e
  simp only [pairing, h, hn, inner_zero_right, inner_zero_left, sub_zero] at e
  simpa [w] using e

theorem norm (g : G) (v : Primitive) : ‖A.rep g v‖ = ‖v‖ := by
  have hn : (A.rep g (v.1,0)).2 = 0 := A.negative g rfl
  have hp : (A.rep g (0,v.2)).1 = 0 := A.positive g rfl
  have he := A.preserves g (v.1,0) (v.1,0)
  have hf := A.preserves g (0,v.2) (0,v.2)
  rw [negative_sq _ hn, negative_sq _ rfl, neg_inj] at he
  rw [positive_sq _ hp, positive_sq _ rfl] at hf
  have h₁ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he
  have h₂ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hf
  conv_lhs => rw [show v = (v.1,0) + (0,v.2) by simp [Prod.mk_add_mk], map_add]
  simp only [Prod.norm_def, Prod.fst_add, Prod.snd_add, hn, hp, add_zero, zero_add, h₁, h₂]

end Action
end ArchimedeanHeightPairing.Hodge
