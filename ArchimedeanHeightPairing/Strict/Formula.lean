module

public import ArchimedeanHeightPairing.Strict.Intersection
public import ArchimedeanHeightPairing.Pairing.Continuity
public import ArchimedeanHeightPairing.Pairing.Value
import Mathlib.Tactic

/-!
# The coefficient in terms of the original components

We may solve the vertical correction problem on the modification.
After projection the solution solves the original intersection
equation. The ambiguity by a multiple of the total fibre drops out
of the pairing. The bilinear Penrose identity expresses exactly this
independence.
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

variable {α β : Form E X}

@[expose] def slope (α β : Form E X) :=
  (A.original.moorePenroseInverse *ᵥ A.degree α) ⬝ᵥ A.degree β

theorem degree_sum [SecondCountableTopology X] (hα : FibreTrivial D α) :
    orders D ⬝ᵥ A.degree α = 0 := by
  have h := A.ambient_zero hα
  rwa [total_dot, (A.supported α).dot, A.strictTransform_mult] at h

theorem reduced_sum [SecondCountableTopology X] (h : Reduced D) (hα : FibreTrivial D α) :
    ∑ C, A.degree α C = 0 := by
  simpa only [dotProduct, orders, h _, Nat.cast_one, one_mul] using A.degree_sum hα

theorem projection_solution (hα : FibreTrivial D α) :
    A.original *ᵥ A.restrict (A.correction (R.ambient α)) = A.degree α := by
  have he : A.intersection *ᵥ A.correction (R.ambient α) = A.deg (R.ambient α) :=
    A.inverse_on_degree_zero _ (A.ambient_zero hα)
  have hu : A.Supported (A.intersection *ᵥ A.correction (R.ambient α)) := he.symm ▸ A.supported α
  rw [A.projection _ hu, he]
  rfl

theorem correction_original (hα : FibreTrivial D α) :
    A.original *ᵥ (A.original.moorePenroseInverse *ᵥ A.degree α) = A.degree α := by
  rw [← A.projection_solution hα, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_moorePenroseInverse_mul_self]

theorem coefficient_eq (hα : FibreTrivial D α) (hβ : FibreTrivial D β) :
    A.coefficient (R.ambient α) (R.ambient β) = A.slope α β := by
  let a := A.restrict (A.correction (R.ambient α))
  let b := A.restrict (A.correction (R.ambient β))
  have ha : A.original *ᵥ a = A.degree α := A.projection_solution hα
  have hb : A.original *ᵥ b = A.degree β := A.projection_solution hβ
  have he := A.original.dotProduct_mulVec_moorePenroseInverse_mulVec b a
  rw [← Matrix.mulVec_transpose, A.original_symmetric.eq, hb, ha, dotProduct_comm,
    ← ha, Matrix.dotProduct_mulVec b, ← Matrix.mulVec_transpose, A.original_symmetric.eq, hb,
    dotProduct_comm (A.degree β) a, ha] at he
  rw [coefficient, (A.supported β).dot]
  exact he.symm

theorem slope_nonpositive (hα : FibreTrivial D α) : A.slope α α ≤ 0 := by
  rw [← A.coefficient_eq hα hα]
  exact A.coefficient_nonpos (A.ambient_zero hα)

theorem slope_zero_iff (hα : FibreTrivial D α) : A.slope α α = 0 ↔ A.degree α = 0 := by
  rw [← A.coefficient_eq hα hα, A.degree_zero]
  constructor
  · intro h
    have hd := A.inverse_on_degree_zero _ (A.ambient_zero hα)
    change A.intersection *ᵥ A.correction (R.ambient α) = A.deg (R.ambient α) at hd
    have hr := A.radical (A.correction (R.ambient α)) (by rw [hd]; exact h)
    exact hd.symm.trans ((A.kernel _).mpr hr)
  exact fun h => A.coefficient_zero (.inl h)

end Branches

namespace Height

variable [SecondCountableTopology X] {α β : Form E X} {h : ℂ → ℝ}
    (hh : Height D α β h) (hα : FibreTrivial D α) (hβ : FibreTrivial D β) (A)
include hh hα hβ

/-- The exact matrix formula, indexed by the irreducible analytic subsets of X₀. -/
theorem original_formula :
    Extends h ((A.original.moorePenroseInverse *ᵥ A.degree α) ⬝ᵥ A.degree β) := by
  change Extends h (A.slope α β)
  rw [← A.coefficient_eq hα hβ]
  exact hh.extends_of_finite hα hβ (hh.two_sided_asymptotic A hα hβ)

theorem componentwise (hz : A.degree α = 0 ∨ A.degree β = 0) : Extends h 0 :=
  hh.neutral hα hβ A (hz.imp (A.degree_zero α).mp (A.degree_zero β).mp)

end Height
end ArchimedeanHeightPairing
