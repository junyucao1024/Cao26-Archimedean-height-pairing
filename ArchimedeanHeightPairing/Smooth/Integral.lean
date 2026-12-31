module

public import ArchimedeanHeightPairing.Smooth.Operator
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Integrating a smooth family against a fixed integrable weight

This applies also to logarithmic weights, since differentiability
is needed only for the other factor.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Classical

namespace ArchimedeanHeightPairing.Regular

open MeasureTheory

namespace Sections

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {μ : Measure K} {w : K → ℝ}

theorem integrable (hw : Integrable w μ) (f : C(K,ℝ)) :
    Integrable (fun k => f k * w k) μ :=
  hw.bdd_mul f.continuous.aestronglyMeasurable (Eventually.of_forall f.norm_coe_le_norm)

@[expose] def integrate (hw : Integrable w μ) : C(K,ℝ) →L[ℝ] ℝ := by
  let l : C(K,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ k, f k * w k ∂μ
      map_add' := fun f g => by
        simp only [add_apply,add_mul]
        exact integral_add (integrable hw f) (integrable hw g)
      map_smul' := fun r f => by
        simp only [smul_apply,smul_eq_mul,mul_assoc,RingHom.id_apply,integral_const_mul] }
  have h (f : C(K,ℝ)) : ‖l f‖ ≤ (∫ k, ‖w k‖ ∂μ) * ‖f‖ := by
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le (hw.norm.mul_const _) (Eventually.of_forall fun k => ?_)
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm k) (norm_nonneg _)
  exact l.mkContinuous (σ := RingHom.id ℝ) (E := C(K,ℝ)) (F := ℝ) _ h

theorem integrate_apply (hw : Integrable w μ) (f : C(K,ℝ)) :
    integrate hw f = ∫ k, f k * w k ∂μ := rfl

variable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    {s : E} {A : Set Z} {ν : Measure Z} {ρ : Z → ℝ} {g : E → Z → ℝ}

theorem under_integral (hc : IsCompact A) (hm : MeasurableSet A)
    (hρ : IntegrableOn ρ A ν)
    (hg : ∀ z ∈ A, ContDiffAt ℝ ∞ (Function.uncurry g) (s,z)) :
    ContDiffAt ℝ ∞ (fun t => ∫ z in A, g t z * ρ z ∂ν) s := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hc
  let f := fun t (z : A) => g t z.val
  have hl : Local Subtype.val f s :=
    ⟨continuous_subtypeVal,fun z => ⟨_,hg z z.property,Eventually.of_forall fun _ => rfl⟩⟩
  have h := (integrableOn_iff_comap_subtypeVal hm).mp hρ
  have hd := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := C(A,ℝ)) (F := ℝ) (n := ∞) (integrate h)
  refine (hd.contDiffAt.comp s hl.smooth).congr_of_eventuallyEq ?_
  filter_upwards [hl.packed] with t ht
  rw [Function.comp_apply,integrate_apply,← integral_subtype_comap hm]
  exact integral_congr_ae (Eventually.of_forall fun x => congrArg (· * ρ x.val) (ht x).symm)

end Sections

end ArchimedeanHeightPairing.Regular
