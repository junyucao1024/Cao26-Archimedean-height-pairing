module

public import ArchimedeanHeightPairing.Strict.Pullback
import Mathlib.Tactic

/-!
# Intersection numbers on the original surface

Intersect a strict transform with the numerical pullback of the other
curve. Reciprocity gives the projection formula, including for real
vertical divisors. Zariski's lemma follows by descent from the
annular energy estimate on the modification.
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

/-- Row C is evaluated on the strict transform of C. -/
@[expose] def original : Matrix (Irreducible D) (Irreducible D) ℝ :=
  Matrix.of fun C T =>
    (A.intersection *ᵥ A.numerical (Pi.single T 1)) (A.strictTransform C)

theorem original_entry (C T : Irreducible D) :
    A.original C T = A.deg (A.divisor (A.numerical (Pi.single T 1))).γ
      (A.strictTransform C) := by rw [divisor_degree]; rfl

theorem pullback_reciprocity (u : A.Index → ℝ)
    (hu : A.Supported (A.intersection *ᵥ u)) (b : Irreducible D → ℝ) :
    b ⬝ᵥ A.restrict (A.intersection *ᵥ u) =
      A.restrict u ⬝ᵥ A.restrict (A.intersection *ᵥ A.numerical b) := by
  rw [← (A.orthogonal b).dot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    A.symmetric.eq, dotProduct_comm _ (A.numerical b), hu.dot, A.restrict_numerical]

theorem original_symmetric : A.original.IsSymm := by
  ext C T
  have h := A.pullback_reciprocity _ (A.orthogonal (Pi.single C 1)) (Pi.single T 1)
  rw [A.restrict_numerical, single_dotProduct, one_mul, single_dotProduct, one_mul] at h
  exact h

theorem projection (u : A.Index → ℝ) (hu : A.Supported (A.intersection *ᵥ u)) :
    A.original *ᵥ A.restrict u = A.restrict (A.intersection *ᵥ u) := by
  funext C
  have h := A.pullback_reciprocity u hu (Pi.single C 1)
  rw [single_dotProduct, one_mul, dotProduct_comm] at h
  refine (Finset.sum_congr rfl (fun T _ => ?_)).trans h.symm
  exact congrArg (· * A.restrict u T) (congrFun (congrFun A.original_symmetric.eq C) T).symm

theorem original_mul (b : Irreducible D → ℝ) :
    A.original *ᵥ b = A.restrict (A.intersection *ᵥ A.numerical b) := by
  simpa only [A.restrict_numerical] using A.projection _ (A.orthogonal b)

theorem original_form (a b : Irreducible D → ℝ) :
    a ⬝ᵥ (A.original *ᵥ b) = A.numerical a ⬝ᵥ (A.intersection *ᵥ A.numerical b) := by
  rw [A.original_mul, (A.orthogonal b).dot, A.restrict_numerical]

theorem original_semidefinite (a : Irreducible D → ℝ) : a ⬝ᵥ (A.original *ᵥ a) ≤ 0 := by
  rw [A.original_form]
  exact A.semidefinite _

variable [SecondCountableTopology X]

theorem original_fibre : A.original *ᵥ orders D = 0 := by
  rw [← A.strictTransform_mult]
  have h : A.Supported (A.intersection *ᵥ A.multiplicity) := by
    rw [A.kills_fibre]
    exact fun _ _ => rfl
  rw [A.projection _ h, A.kills_fibre]
  rfl

theorem original_radical (a : Irreducible D → ℝ) (h : a ⬝ᵥ (A.original *ᵥ a) = 0) :
    ∃ r : ℝ, a = r • orders D := by
  rw [A.original_form] at h
  obtain ⟨r, hr⟩ := A.radical _ h
  refine ⟨r, ?_⟩
  have he := congrArg A.restrict hr
  rw [A.restrict_numerical] at he
  rw [← A.strictTransform_mult]
  exact he

theorem original_kernel (a : Irreducible D → ℝ) :
    A.original *ᵥ a = 0 ↔ ∃ r : ℝ, a = r • orders D := by
  constructor
  · intro h
    exact A.original_radical _ (by rw [h, dotProduct_zero])
  rintro ⟨r, rfl⟩
  rw [Matrix.mulVec_smul, A.original_fibre, smul_zero]

theorem reduced_kernel (h : Reduced D) (a : Irreducible D → ℝ) :
    A.original *ᵥ a = 0 ↔ ∃ r : ℝ, ∀ C, a C = r := by
  rw [A.original_kernel]
  apply exists_congr
  intro r
  rw [funext_iff]
  simp only [Pi.smul_apply, smul_eq_mul, orders, h _, Nat.cast_one, mul_one]

theorem negative_definite (a : Irreducible D → ℝ) (h : a ⬝ᵥ orders D = 0) (hne : a ≠ 0) :
    a ⬝ᵥ (A.original *ᵥ a) < 0 := by
  refine (A.original_semidefinite a).lt_of_ne fun he => ?_
  obtain ⟨r, hr⟩ := A.original_radical a he
  apply hne
  apply dotProduct_self_eq_zero.mp
  calc
    a ⬝ᵥ a = a ⬝ᵥ (r • orders D) := by rw [← hr]
    _ = 0 := by rw [dotProduct_smul, h, smul_zero]

end Branches
end ArchimedeanHeightPairing
