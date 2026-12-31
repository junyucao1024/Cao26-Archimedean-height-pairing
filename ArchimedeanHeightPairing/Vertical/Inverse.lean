module

public import ArchimedeanHeightPairing.Vertical.Intersection
public import TauCeti.Analysis.Matrix.MoorePenrose
import Mathlib.Tactic

/-!
# The Moore–Penrose correction

The total-degree condition is orthogonality to the multiplicity vector.
The residual of the pseudoinverse belongs to the kernel. Since it is
also orthogonal to the kernel it vanishes, including in rank zero.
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

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [T2Space Y]
    [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B] [SecondCountableTopology Y]

@[expose] def correction (F : DiscForm Y) :=
  A.intersection.moorePenroseInverse *ᵥ A.deg F

@[expose] def corrected (F : DiscForm Y) : DiscForm Y :=
  F - (A.divisor (A.correction F)).γ

@[expose] def coefficient (F J : DiscForm Y) : ℝ :=
  A.correction F ⬝ᵥ A.deg J

theorem smooth_corrected (hF : ∀ y, DiscForm.SmoothAt B F y) (y : Y) :
    DiscForm.SmoothAt B (A.corrected F) y :=
  (hF y).sub ((A.divisor _).smooth y)

variable [MeasurableSpace X] [BorelSpace X]

theorem inverse_on_degree_zero (a : A.Index → ℝ) (h : A.total a = 0) :
    A.intersection *ᵥ (A.intersection.moorePenroseInverse *ᵥ a) = a := by
  let M := A.intersection
  let d := a - M *ᵥ (M.moorePenroseInverse *ᵥ a)
  have hh : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr A.symmetric
  have hk : M *ᵥ d = 0 := by
    rw [← hh.eq, ← Matrix.moorePenroseInverse_mulVec_eq_zero_iff]
    rw [show d = a - M *ᵥ (M.moorePenroseInverse *ᵥ a) from rfl]
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec _ M,
      Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.moorePenroseInverse_mul_self_mul, sub_self]
  obtain ⟨c, hc⟩ := (A.kernel d).mp hk
  have hd : A.multiplicity ⬝ᵥ d = 0 := by
    rw [← A.total_dot, show d = a - A.intersection *ᵥ (M.moorePenroseInverse *ᵥ a) from rfl,
      A.total_sub, h, A.image_total, sub_zero]
  have h0 : d = 0 := dotProduct_self_eq_zero.mp <| by
    calc
      d ⬝ᵥ d = (c • A.multiplicity) ⬝ᵥ d := by rw [← hc]
      _ = 0 := by rw [smul_dotProduct, hd, smul_zero]
  exact (sub_eq_zero.mp h0).symm

theorem correction_degree (h : A.total (A.deg F) = 0) :
    A.deg (A.divisor (A.correction F)).γ = A.deg F := by
  rw [A.divisor_degree, correction, A.inverse_on_degree_zero _ h]

theorem neutral (hF : ∀ y, DiscForm.SmoothAt B F y) (h : A.total (A.deg F) = 0) :
    A.deg (A.corrected F) = 0 := by
  rw [corrected, A.deg_sub (fun y _ => (hF y).toRegularAt)
    (fun y _ => ((A.divisor _).smooth y).toRegularAt), A.correction_degree h, sub_self]

omit [MeasurableSpace X] [BorelSpace X] in
theorem coefficient_zero {J : DiscForm Y} (h : A.deg F = 0 ∨ A.deg J = 0) :
    A.coefficient F J = 0 := by
  rcases h with h|h
  · rw [coefficient, correction, h, Matrix.mulVec_zero, zero_dotProduct]
  · rw [coefficient, h, dotProduct_zero]

theorem coefficient_symm {J : DiscForm Y} (hf : A.total (A.deg F) = 0)
    (hj : A.total (A.deg J) = 0) : A.coefficient F J = A.coefficient J F := by
  have h := A.reciprocity (A.correction F) (A.correction J) (A.divisor _) (A.divisor _)
  rwa [A.correction_degree hj, A.correction_degree hf] at h

theorem coefficient_nonpos (hf : A.total (A.deg F) = 0) : A.coefficient F F ≤ 0 := by
  have h := A.semidefinite (A.correction F)
  rwa [← A.divisor_degree, A.correction_degree hf] at h

end Branches
end ArchimedeanHeightPairing
