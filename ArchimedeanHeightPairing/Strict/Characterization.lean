module

public import ArchimedeanHeightPairing.Strict.Formula
public import ArchimedeanHeightPairing.Vertical.Independent
import Mathlib.Tactic

/-!
# A geometric characterization of the matrix in the height formula

Each column is obtained from a logarithmic metric. Its orders on the
strict transforms are prescribed. Its curvature has degree zero on
contracted components. These conditions determine the original
intersection matrix, with no choice of inverse in the definition.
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

@[expose] def Intersections (M : Matrix (Irreducible D) (Irreducible D) ℝ) : Prop :=
  ∀ C, ∃ b : A.Index → ℝ, ∃ H G, A.restrict b = Pi.single C 1 ∧
    A.LogMetric b H G ∧ A.Supported (A.deg G) ∧
    ∀ T, M T C = A.deg G (A.strictTransform T)

theorem chern_degree {b : A.Index → ℝ} {H : Y → ℝ} {G : DiscForm Y}
    (h : A.LogMetric b H G) : A.deg G = A.intersection *ᵥ b := by
  obtain ⟨K, F, hf, he⟩ := A.chern b
  exact (h.independent hf).trans he

theorem intersections : A.Intersections A.original := by
  intro C
  let b := A.numerical (Pi.single C 1)
  obtain ⟨H, G, h, he⟩ := A.chern b
  refine ⟨b, H, G, A.restrict_numerical _, h, ?_, fun T => ?_⟩
  · rw [he]
    exact A.orthogonal _
  rw [he]
  rfl

variable {A} {M : Matrix (Irreducible D) (Irreducible D) ℝ}

theorem Intersections.unique (h : A.Intersections M) : M = A.original := by
  ext T C
  obtain ⟨b, H, G, hb, hg, hd, he⟩ := h C
  rw [A.chern_degree hg] at hd he
  have hr := A.numerical_unique hd
  rw [hb] at hr
  rw [he, ← hr]
  rfl

end Branches

theorem Height.intersection_formula [SecondCountableTopology X]
    {α β : Form E X} {h : ℂ → ℝ} (hh : Height D α β h)
    (hα : FibreTrivial D α) (hβ : FibreTrivial D β) (A : Branches B R.π) :
    (∃! M, A.Intersections M) ∧
      ∀ M, A.Intersections M → Extends h ((M.moorePenroseInverse *ᵥ A.degree α) ⬝ᵥ A.degree β) := by
  refine ⟨⟨A.original, A.intersections, fun _ h => h.unique⟩, fun M hM => ?_⟩
  rw [hM.unique]
  exact Height.original_formula A hh hα hβ

end ArchimedeanHeightPairing
