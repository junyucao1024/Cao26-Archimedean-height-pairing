module

public import ArchimedeanHeightPairing.Strict.Identification
public import ArchimedeanHeightPairing.Vertical.Inverse
import Mathlib.Tactic

/-!
# Degrees on the original components

The integral over a possibly singular irreducible curve is the integral
on its normalization. Contracted components have zero pullback by the
chain rule. Thus no exceptional term occurs in the degree vector.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Reduction
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {E X B Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace Y] [ChartedSpace B Y]
    {D : Degeneration E X 1} {t s : ℂ}

open ArchimedeanHeightPairing.FibreAnalysis.Central ArchimedeanHeightPairing.FibreAnalysis.Analytic

variable {R : Resolution B Y D 0} {A : Branches B R.π} {i j : A.Index} {x : X}

open scoped Classical Matrix

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [T2Space Y]


abbrev Irreducible (D : Degeneration E X 1) := ↥(components (analytic E D.π))

instance component_fintype (D : Degeneration E X 1) : Fintype (Irreducible D) :=
  D.finite_components.fintype

@[expose] def orders (D : Degeneration E X 1) (C : Irreducible D) :=
  (Central.multiplicity E D.π C.val : ℝ)

@[expose] def Reduced (D : Degeneration E X 1) : Prop :=
  ∀ C : Irreducible D, Central.multiplicity E D.π C.val = 1

namespace Form

omit [T2Space X] in
theorem pull_const (α : Form E X) (x : X) (z v : ℂ) :
    α.pull (fun _ : ℂ => x) z v = 0 := by
  have hh := α.homogeneous x 0 0
  simp at hh
  rw [pull, mfderiv_const]
  exact hh

end Form

namespace Branches

variable (A)

@[expose] def strictTransform (C : Irreducible D) : A.Index := (A.identify.symm C).val

@[expose] def restrict (v : A.Index → ℝ) (C : Irreducible D) := v (A.strictTransform C)

@[expose] def degree (α : Form E X) := A.restrict (A.deg (R.ambient α))

/-- Vanishing on the components that are mapped to points. -/
@[expose] def Supported (v : A.Index → ℝ) : Prop := ∀ i, ¬A.Strict i → v i = 0

theorem strictTransform_strict (C : Irreducible D) : A.Strict (A.strictTransform C) :=
  (A.identify.symm C).property

theorem strictTransform_image (C : Irreducible D) :
    A.support (A.strictTransform C) = C.val :=
  congrArg Subtype.val (A.identify.apply_symm_apply C)

theorem strictTransform_of (z : A.Component) : A.strictTransform (A.identify z) = z.val :=
  congrArg Subtype.val (A.identify.symm_apply_apply z)

theorem strictTransform_mult [SecondCountableTopology X] :
    A.restrict A.multiplicity = orders D := by
  funext C
  rw [restrict, multiplicity, (A.strictTransform_strict C).multiplicity,
    A.strictTransform_image, orders]

theorem degree_eq (α : Form E X) (C : Irreducible D) :
    A.degree α C = Curve.degree (A.metric (A.strictTransform C))
      (DiscForm.pull (A.curve (A.strictTransform C)) (DiscForm.ofForm α)) := rfl

omit [T2Space X] in
theorem supported (α : Form E X) : A.Supported (A.deg (R.ambient α)) := by
  intro i hi
  have hc : (A.support i).Subsingleton := (A.support i).subsingleton_or_nontrivial.resolve_right hi
  have h : A.density (R.ambient α) i = 0 := by
    funext z
    let p := fun w => A.curve i ((Curve.chart z).symm w)
    have he : p =ᶠ[𝓝 (Curve.chart z z)] (fun _ => A.curve i z) :=
      Eventually.of_forall fun _ => hc (mem_range_self _) (mem_range_self _)
    change α.pull p (Curve.chart z z) 1 / _ = 0
    rw [α.pull_congr he, α.pull_const, zero_div]
  change (∫ z, A.density (R.ambient α) i z ∂(A.metric i).volume) = 0
  rw [h]
  exact integral_zero _ _

variable {A} {v w : A.Index → ℝ}

theorem Supported.dot (hw : A.Supported w) (v : A.Index → ℝ) :
    v ⬝ᵥ w = A.restrict v ⬝ᵥ A.restrict w := by
  rw [dotProduct, ← Fintype.sum_subtype_add_sum_subtype A.Strict]
  have hz : (∑ i : {i // ¬ A.Strict i}, v i.val * w i.val) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hw i i.property, mul_zero]
  rw [hz, add_zero]
  exact Fintype.sum_equiv A.identify _ _ fun z => by
    simp only [restrict, A.strictTransform_of]

theorem Supported.eq_zero (hw : A.Supported w) : A.restrict w = 0 ↔ w = 0 := by
  constructor
  · intro he
    exact dotProduct_self_eq_zero.mp (by rw [hw.dot, he, dotProduct_zero])
  · rintro rfl
    rfl

theorem degree_zero (α : Form E X) : A.degree α = 0 ↔ A.deg (R.ambient α) = 0 :=
  (A.supported α).eq_zero

end Branches
end ArchimedeanHeightPairing
