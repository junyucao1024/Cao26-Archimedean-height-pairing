module

public import ArchimedeanHeightPairing.Model.Positive
import Mathlib.Tactic

/-!
# Component labels for model functions

The value on each strict transform is prescribed. On contracted
curves allow any zero-one labels with disjoint supports. Their choice
does not affect the central area or the specialization of ambient forms.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ContDiff Classical Manifold

namespace ArchimedeanHeightPairing

variable {E X B Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace Y] [ChartedSpace B Y]
    {D : Degeneration E X 1} {t s : ℂ}

open ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry.Snc Resolution
open scoped Classical

namespace Branches

variable {R : Resolution B Y D 0} (A : Branches B R.π)
    [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [T2Space Y]
    [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y]


structure Labels (A : Branches B R.π) where
  value : Irreducible D → A.Index → ℝ
  binary : ∀ C j, value C j = 0 ∨ value C j = 1
  separated : ∀ {C T}, C ≠ T → ∀ j, value C j + value T j ≤ 1
  strict : ∀ C j, A.Strict j → value C j = if j = A.strictTransform C then 1 else 0

@[expose] def selector (C : Irreducible D) (j : A.Index) : ℝ :=
  if j = A.strictTransform C then 1 else 0

omit [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y] in
theorem selector_binary (C : Irreducible D) (j : A.Index) :
    A.selector C j = 0 ∨ A.selector C j = 1 := by unfold selector; split <;> simp

omit [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y] in
theorem selectors {C T : Irreducible D} (h : C ≠ T) (j : A.Index) :
    A.selector C j + A.selector T j ≤ 1 := by
  have he : A.strictTransform C ≠ A.strictTransform T :=
    fun e => h (A.identify.symm.injective (Subtype.ext e))
  by_cases hj : j = A.strictTransform C
  · simp [selector, hj, he]
  rw [selector, ite_eq_right hj, zero_add]
  rcases A.selector_binary T j with h'|h' <;> simp [h']


@[expose] def isolated : A.Labels where
  value := A.selector
  binary := A.selector_binary
  separated := A.selectors
  strict := fun _ _ _ => rfl

@[expose] def weight (C : Irreducible D) := (Real.sqrt (A.componentArea C))⁻¹

omit [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y] in
theorem weight_pos (C : Irreducible D) : 0 < A.weight C :=
  inv_pos.mpr (Real.sqrt_pos.mpr (A.area_pos C))

omit [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y]
    [T2Space X] [IsManifold 𝓘(ℂ,E) ω X] in
theorem contracted_area (i : A.Index) (hi : ¬A.Strict i) (z : A.part i) : A.density R.area i z = 0 := by
  have hc : (A.support i).Subsingleton := (A.support i).subsingleton_or_nontrivial.resolve_right hi
  have he : A.curve i ∘ (Curve.chart z).symm = fun _ => A.curve i z :=
    funext fun _ => hc (mem_range_self _) (mem_range_self _)
  change MetricForm.form D.kahler.toLocalPotentials (A.curve i ∘ (Curve.chart z).symm)
    (Curve.chart z z) / _ = _
  rw [he]
  simp [MetricForm.form,levi,ArchimedeanHeightPairing.LocalGeometry.TestFunction.second,Function.comp_def]

omit [T2Space X] [IsManifold 𝓘(ℂ,E) ω X]
    [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y] in
theorem area_supported : A.Supported (A.deg R.area) := by
  intro i hi
  change (∫ z, A.density R.area i z ∂(A.metric i).volume) = 0
  simp [A.contracted_area i hi]

omit [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y] in
theorem Labels.total {A : Branches B R.π} (L : A.Labels) {a : A.Index → ℝ}
    (ha : A.Supported a) (C : Irreducible D) :
    A.total (fun i => L.value C i * a i) =
      A.mult (A.strictTransform C) * a (A.strictTransform C) := by
  rw [Branches.total,Finset.sum_eq_single_of_mem (A.strictTransform C) (Finset.mem_univ _)]
  · rw [L.strict C _ (A.strictTransform_strict C),ite_eq_left rfl,one_mul]
  intro i _ hi
  by_cases he : A.Strict i
  · rw [L.strict C _ he,ite_eq_right hi,zero_mul,mul_zero]
  rw [ha i he,mul_zero,mul_zero]

end Branches

end ArchimedeanHeightPairing
