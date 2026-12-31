module

public import ArchimedeanHeightPairing.Strict.Degree
import Mathlib.Tactic

/-!
# Numerical pullback to the modification

Prescribe the coefficients on the strict transforms and the
intersection numbers on the exceptional curves. A vector in the
kernel of this linear system has square zero, hence is a multiple of
the total fibre. Its coefficient on one strict transform is zero,
so the multiple is zero. This constructs the numerical pullback
without an assumption on the exceptional intersection matrix.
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

variable [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y]
    [MeasurableSpace X] [BorelSpace X]

namespace Branches
variable (A)

@[expose] def equations : (A.Index → ℝ) →ₗ[ℝ] (A.Index → ℝ) where
  toFun u i := if A.Strict i then u i else (A.intersection *ᵥ u) i
  map_add' u v := by
    ext i
    by_cases h : A.Strict i <;> simp [h, Matrix.mulVec_add]
  map_smul' r u := by
    ext i
    by_cases h : A.Strict i <;> simp [h, Matrix.mulVec_smul]

omit [MeasurableSpace X] [BorelSpace X] in
theorem equations_apply (u : A.Index → ℝ) (i : A.Index) :
    A.equations u i = if A.Strict i then u i else (A.intersection *ᵥ u) i := rfl

theorem equations_bijective : Function.Bijective A.equations := by
  suffices h : Function.Injective A.equations from ⟨h, LinearMap.surjective_of_injective h⟩
  apply LinearMap.ker_eq_bot.mp
  refine LinearMap.ker_eq_bot'.mpr fun u hu => ?_
  have hzero (i : A.Index) : u i * (A.intersection *ᵥ u) i = 0 := by
    have he := congrFun hu i
    rw [equations_apply, Pi.zero_apply] at he
    split at he <;> simp only [he, zero_mul, mul_zero]
  obtain ⟨r, hr⟩ := A.radical u (Finset.sum_eq_zero fun i _ => hzero i)
  obtain ⟨i, hi⟩ := A.exists_strict
  have hh := congrFun hu i
  rw [equations_apply, ite_eq_left hi, hr, Pi.smul_apply, smul_eq_mul, multiplicity, Pi.zero_apply] at hh
  have hn : (A.mult i : ℝ) ≠ 0 := by exact_mod_cast (A.mult_pos i).ne'
  rw [hr, (mul_eq_zero.mp hh).resolve_right hn, zero_smul]

@[expose] def prescribed (b : Irreducible D → ℝ) (i : A.Index) :=
  if hi : A.Strict i then b (A.identify ⟨i, hi⟩) else 0

@[expose] def numerical (b : Irreducible D → ℝ) : A.Index → ℝ :=
  (LinearEquiv.ofBijective A.equations A.equations_bijective).symm (A.prescribed b)

theorem numerical_equations (b : Irreducible D → ℝ) :
    A.equations (A.numerical b) = A.prescribed b :=
  (LinearEquiv.ofBijective A.equations A.equations_bijective).apply_symm_apply _

theorem restrict_numerical (b : Irreducible D → ℝ) : A.restrict (A.numerical b) = b := by
  funext C
  have h := congrFun (A.numerical_equations b) (A.strictTransform C)
  rw [equations_apply, ite_eq_left (A.strictTransform_strict C), prescribed,
    dite_eq_left (A.strictTransform_strict C)] at h
  change A.restrict (A.numerical b) C = b (A.identify (A.identify.symm C)) at h
  rwa [A.identify.apply_symm_apply] at h

theorem orthogonal (b : Irreducible D → ℝ) :
    A.Supported (A.intersection *ᵥ A.numerical b) := by
  intro i hi
  have h := congrFun (A.numerical_equations b) i
  rwa [equations_apply, ite_eq_right hi, prescribed, dite_eq_right hi] at h

theorem numerical_unique {u : A.Index → ℝ}
    (hu : A.Supported (A.intersection *ᵥ u)) : A.numerical (A.restrict u) = u := by
  apply A.equations_bijective.1
  rw [A.numerical_equations]
  funext i
  rw [equations_apply, prescribed]
  by_cases hi : A.Strict i
  · rw [dite_eq_left hi, ite_eq_left hi, restrict, strictTransform_of]
  rw [dite_eq_right hi, ite_eq_right hi, hu i hi]

theorem exceptional_negative (u : A.Index → ℝ) (hu : A.restrict u = 0) (hne : u ≠ 0) :
    u ⬝ᵥ (A.intersection *ᵥ u) < 0 := by
  refine (A.semidefinite u).lt_of_ne fun he => ?_
  obtain ⟨r, hr⟩ := A.radical u he
  obtain ⟨i, hi⟩ := A.exists_strict
  have hh := congrFun hu (A.identify ⟨i, hi⟩)
  rw [restrict, strictTransform_of, hr, Pi.smul_apply, smul_eq_mul, multiplicity, Pi.zero_apply] at hh
  have hn : (A.mult i : ℝ) ≠ 0 := by exact_mod_cast (A.mult_pos i).ne'
  exact hne (hr.trans (by rw [(mul_eq_zero.mp hh).resolve_right hn, zero_smul]))

end Branches
end ArchimedeanHeightPairing
