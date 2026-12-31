module

public import ArchimedeanHeightPairing.Hodge.Filter
public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# The finite-index subgroup of §5

Each marked integral basis vector in the quotient has finite orbit
because the Hodge decomposition makes the action isometric for
a positive norm. This treats the transcendental part as well.
-/

public section
noncomputable section

open Set Filter Metric
open scoped RealInnerProductSpace Classical

namespace ArchimedeanHeightPairing.Hodge

variable {G : Type*} [Group G]

namespace Action

variable (A : Action G)

theorem finite_image : Finite A.rep.range := by
  let S (i : Fin 20) := closedBall (0 : Primitive) ‖A.lattice i‖ ∩
    (Submodule.span ℤ (range A.lattice) : Set Primitive)
  have hs (i : Fin 20) : (S i).Finite :=
    ZSpan.setFinite_inter A.lattice isBounded_closedBall
  let (i : Fin 20) : Finite (S i) := (hs i).to_subtype
  have he (r : A.rep.range) (i : Fin 20) : r.val (A.lattice i) ∈ S i := by
    obtain ⟨g,hg⟩ := r.property
    rw [← hg]
    exact ⟨by simp [mem_closedBall, A.norm], A.integral g i⟩
  let φ (r : A.rep.range) (i : Fin 20) : S i := ⟨_,he r i⟩
  refine Finite.of_injective φ ?_
  intro r t h
  apply Subtype.ext
  exact LinearEquiv.toLinearMap_injective
    (A.lattice.ext (fun i => congrArg (fun u => (u i).val) h))

theorem kernel_index : A.rep.ker.FiniteIndex := by
  let := A.finite_image
  let : Finite (G ⧸ A.rep.ker) :=
    Finite.of_equiv A.rep.range (QuotientGroup.quotientKerEquivRange A.rep).symm
  exact Subgroup.finiteIndex_of_finite_quotient

/-- Fixing the primitive real (1,1)-quotient. This allows a
nontrivial finite action on the period plane. -/
@[expose] def subgroup : Subgroup G where
  carrier := {g | ∀ v : Primitive, v.2 = 0 → A.rep g v = v}
  one_mem' _ _ := A.part_one _
  mul_mem' {g h} hg hh v hv := by
    rw [map_mul, mul_apply_eq_comp, hh v hv, hg v hv]
  inv_mem' {g} hg v hv := by
    apply (A.rep g).injective
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, hg v hv]
    rfl

theorem finite_index : A.subgroup.FiniteIndex := by
  let := A.kernel_index
  refine Subgroup.finiteIndex_of_le (H := A.rep.ker) ?_
  intro g hg v _
  rw [MonoidHom.mem_ker.mp hg]
  rfl

theorem factorial (g : G) : g ^ A.subgroup.index.factorial ∈ A.subgroup := by
  let := A.finite_index
  obtain ⟨k,hk⟩ := A.subgroup.index_normalCore_dvd_factorial_index
  rw [hk, pow_mul]
  exact A.subgroup.normalCore_le (A.subgroup.normalCore.pow_mem
    (A.subgroup.normalCore.pow_index_mem g) k)

/-- The coefficient on the fibre is a linear functional on classes. -/
@[expose] def coefficient (g : G) : Space →ₗ[ℝ] ℝ where
  toFun x := (A.R g x).1 - x.1
  map_add' x y := by rw [map_add, Prod.fst_add, Prod.fst_add]; ring
  map_smul' r x := by simp [mul_sub]

theorem formula {g : G} (hg : g ∈ A.subgroup) {x : Space} (ht : type11 x)
    (hd : degree x = 0) : A.R g x - x = A.coefficient g x • fibre := by
  have hm : middle (A.R g x) = middle x := (A.project g x hd).trans (hg _ ht)
  have h := primitive (A.R g x) ((A.degree_invariant g _).trans hd)
  rw [hm] at h
  change _ = ((A.R g x).1 - x.1) • fibre
  conv_lhs => rw [h]; rhs; rw [primitive x hd]
  rw [sub_smul, add_sub_add_right_eq_sub]

end Action
end ArchimedeanHeightPairing.Hodge
