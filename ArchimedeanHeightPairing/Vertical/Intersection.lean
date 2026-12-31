module

public import ArchimedeanHeightPairing.Vertical.Connected
import Mathlib.Tactic

/-!
# The intersection form of the resolved central fibre

We use the Chern form definition. The i-th column consists of the
degrees on all normalized components of the curvature of a logarithm
with order one on component i and order zero on the other components.
Symmetry, independence of the chosen potentials, and linearity all
follow from the same Green identity. The annular calculation proves
the equality case in the negativity theorem.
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

open ArchimedeanHeightPairing.LocalGeometry.Snc Resolution

namespace Branches

variable {R : Resolution B Y D t} {A : Branches B R.π} {i : level R.π 0}
    {v : A.Point → ℝ} {r : ℝ} {F : DiscForm Y} {H p q w : Y → ℝ}

open ArchimedeanHeightPairing.FibreAnalysis.Spectral

variable {a b : A.Index → ℝ}

open scoped Classical Matrix

variable (A)

@[expose] def multiplicity (j : A.Index) : ℝ := A.mult j

@[expose] def perSheet (b : A.Index → ℝ) (j : A.Index) := b j / A.mult j

theorem total_dot (b : A.Index → ℝ) : A.total b = A.multiplicity ⬝ᵥ b := rfl

theorem weighted_dot (a b : A.Index → ℝ) :
    (A.total fun j => A.perSheet a j * b j) = a ⬝ᵥ b := by
  refine Finset.sum_congr rfl fun j _ => ?_
  change (A.mult j : ℝ) * (A.perSheet a j * b j) = a j * b j
  rw [perSheet, ← mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast (A.mult_pos j).ne')]

theorem constant_order (a : A.Index → ℝ)
    (h : ∀ j l, A.perSheet a j = A.perSheet a l) : ∃ r : ℝ, a = r • A.multiplicity := by
  cases isEmpty_or_nonempty A.Index with
  | inl h₀ => exact ⟨0, funext fun j => isEmptyElim j⟩
  | inr h₀ =>
    obtain ⟨j⟩ := h₀
    refine ⟨A.perSheet a j, funext fun k => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, ← h k j, perSheet, multiplicity,
      div_mul_cancel₀ _ (by exact_mod_cast (A.mult_pos k).ne')]

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [T2Space Y]
    [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y]

@[expose] def divisor (a : A.Index → ℝ) : Vertical (A.perSheet a) :=
  vertical (A.perSheet a)

/-- Intersection matrix on the monomial modification. -/
@[expose] def intersection : Matrix A.Index A.Index ℝ :=
  Matrix.of fun i j => A.deg (A.divisor (Pi.single j 1)).γ i

variable [MeasurableSpace X] [BorelSpace X]

theorem divisor_expansion (a : A.Index → ℝ) (hF : ∀ y, DiscForm.SmoothAt B F y) :
    Expansion (R.integral F (A.divisor a).L.H) (a ⬝ᵥ A.deg F) := by
  rw [← A.weighted_dot]
  exact (A.divisor a).expansion hF

theorem reciprocity (a b : A.Index → ℝ) (U : Vertical (A.perSheet a))
    (W : Vertical (A.perSheet b)) : a ⬝ᵥ A.deg W.γ = b ⬝ᵥ A.deg U.γ := by
  rw [← A.weighted_dot, ← A.weighted_dot]
  exact U.symmetry W

theorem symmetric : A.intersection.IsSymm := by
  ext i j
  have he := A.reciprocity (Pi.single j 1) (Pi.single i 1) (A.divisor _) (A.divisor _)
  rw [single_dotProduct, single_dotProduct, one_mul, one_mul] at he
  exact he

theorem column (a : A.Index → ℝ) (U : Vertical (A.perSheet a)) :
    A.deg U.γ = A.intersection *ᵥ a := by
  funext i
  have he := A.reciprocity (Pi.single i 1) a (A.divisor _) U
  rw [single_dotProduct, one_mul, dotProduct_comm] at he
  refine he.trans (Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg (· * a j) (congrFun (congrFun A.symmetric.eq i) j)

theorem divisor_degree (a : A.Index → ℝ) :
    A.deg (A.divisor a).γ = A.intersection *ᵥ a :=
  A.column a (A.divisor a)

theorem semidefinite (a : A.Index → ℝ) : a ⬝ᵥ (A.intersection *ᵥ a) ≤ 0 := by
  rw [← A.divisor_degree, ← A.weighted_dot]
  exact (A.divisor a).negative

theorem radical (a : A.Index → ℝ) (ha : a ⬝ᵥ (A.intersection *ᵥ a) = 0) :
    ∃ c : ℝ, a = c • A.multiplicity := by
  rw [← A.divisor_degree, ← A.weighted_dot] at ha
  exact A.constant_order a ((A.divisor a).radical ha)

theorem kills_fibre : A.intersection *ᵥ A.multiplicity = 0 := by
  funext i
  have hi := (A.divisor (Pi.single i 1)).degree
  rw [A.total_dot, dotProduct_comm] at hi
  exact (Finset.sum_congr rfl (fun j _ => congrArg (· * A.multiplicity j)
    (congrFun (congrFun A.symmetric.eq i) j).symm)).trans hi

theorem kernel (a : A.Index → ℝ) :
    A.intersection *ᵥ a = 0 ↔ ∃ c : ℝ, a = c • A.multiplicity := by
  constructor
  · intro h
    exact A.radical a (by rw [h, dotProduct_zero])
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, A.kills_fibre, smul_zero]

theorem image_total (a : A.Index → ℝ) : A.total (A.intersection *ᵥ a) = 0 := by
  rw [← A.divisor_degree]
  exact (A.divisor a).degree

end Branches
end ArchimedeanHeightPairing
