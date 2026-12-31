module

public import ArchimedeanHeightPairing.Fibre.Potential
public import ArchimedeanHeightPairing.FibreAnalysis.Heat.Projection
public import ArchimedeanHeightPairing.FibreAnalysis.Heat.Low
import Mathlib.Tactic

/-!
# Spectral projection and preferred potentials

Use a complete orthonormal basis and count eigenvalues with multiplicity.
The constant mode belongs to the projection. It is zero for either
the datum or the solution of a normalized degree-zero problem.
-/

public section
noncomputable section

open Set Filter MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Line M]
    [IsManifold 𝓘(ℂ, Line) ω M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
    {g : KahlerForm 1 M} {a b u v : M → ℝ} {N i : ℕ} {B : Eigenbasis g}

open Heat

/-- Projection onto modes with index less than `N`. -/
@[expose] def proj (B : Eigenbasis g) (N : ℕ) (u : M → ℝ) := evolve B N u 0

/-- Orthogonal remainder of the low spectral projection. -/
@[expose] def tailPart (B : Eigenbasis g) (N : ℕ) (u : M → ℝ) := u - proj B N u

omit [BorelSpace M] in
theorem proj_apply (B : Eigenbasis g) (N : ℕ) (u : M → ℝ) (x : M) :
    proj B N u x = ∑ i ∈ Finset.range N, pair g u (B.vec i) * B.vec i x := by
  simp only [proj, evolve_apply, coeff, mul_zero, Real.exp_zero, one_mul]

omit [BorelSpace M] in
theorem proj_smooth (B : Eigenbasis g) (N : ℕ) (u : M → ℝ) : Smooth 1 (proj B N u) :=
  evolve_smooth B N u 0

omit [BorelSpace M] in
theorem tail_smooth (B : Eigenbasis g) (N : ℕ) (hu : Smooth 1 u) :
    Smooth 1 (tailPart B N u) := hu.sub (proj_smooth B N u)

theorem proj_pair (B : Eigenbasis g) (N : ℕ) (u : M → ℝ) (hv : Smooth 1 v) :
    pair g (proj B N u) v = ∑ i ∈ Finset.range N, pair g u (B.vec i) * pair g (B.vec i) v := by
  simp only [proj, evolve_pair _ _ _ _ hv, coeff, mul_zero, Real.exp_zero, one_mul]

theorem proj_self_adjoint (B : Eigenbasis g) (N : ℕ) (hu : Smooth 1 u) (hv : Smooth 1 v) :
    pair g (proj B N u) v = pair g u (proj B N v) := by
  rw [pair_comm g u, proj_pair B N _ hv, proj_pair B N _ hu]
  exact Finset.sum_congr rfl fun i _ => by rw [pair_comm g u, pair_comm g v, mul_comm]

theorem tail_orth (B : Eigenbasis g) (hi : i < N) (hu : Smooth 1 u) :
    pair g (tailPart B N u) (B.vec i) = 0 := by
  rw [tailPart, pair_sub g hu.continuous (proj_smooth _ _ _).continuous (B.smooth i).continuous,
    proj, evolve_mode B _ 0 hi]
  simp [coeff]

theorem Potential.projection (hu : Potential g a u) (B : Eigenbasis g) (N : ℕ) :
    Potential g (proj B N a) (proj B N u) := by
  refine ⟨proj_smooth _ _ _, fun x => ?_⟩
  rw [proj_apply, Finset.mul_sum, proj, evolve_lap, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, coeff, mul_zero, Real.exp_zero, one_mul,
    neg_mul, hu.coefficient (B.isEigenfunction i), mul_assoc]

theorem Potential.remainder (hu : Potential g a u) (B : Eigenbasis g) (N : ℕ) :
    Potential g (tailPart B N a) (tailPart B N u) := hu.sub (hu.projection B N)

omit [BorelSpace M] in
theorem proj_bound (B : Eigenbasis g) {C U : ℝ} (hb : Bounded B N U)
    (h : ∀ i, i < N → |pair g u (B.vec i)| ≤ C) (x : M) :
    |proj B N u x| ≤ N * (C * U) := by
  rw [proj_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range N, C * U := by
      refine Finset.sum_le_sum fun i hi => ?_
      have h₁ := h i (Finset.mem_range.mp hi)
      rw [abs_mul]
      exact mul_le_mul h₁ (hb i (Finset.mem_range.mp hi) x) (abs_nonneg _)
        ((abs_nonneg _).trans h₁)
    _ = _ := by simp

variable [ConnectedSpace M]

theorem Preferred.low_apply (hu : Preferred g a u) (B : Eigenbasis g) (hN : 0 < N) (x : M) :
    proj B N u x = ∑ i ∈ Finset.Ico 1 N,
      B.vec i x * pair g ((2 * Real.pi) • a) (B.vec i) / B.value i := by
  rw [proj_apply, ← Finset.sum_range_add_sum_Ico _ hN, Finset.sum_range_one,
    orth_zero B hu.2, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [pair_smul_left, ← hu.1.coefficient (B.isEigenfunction i), eq_div_iff
    (B.value_pos (Finset.mem_Ico.mp hi).1).ne']
  ring

/-- Equation (3.2) after taking the scalar product with an eigenfunction. -/
theorem Potential.fourier (hu : Potential g a u) (B : Eigenbasis g) (hi : 0 < i) :
    pair g u (B.vec i) = 2 * Real.pi * pair g a (B.vec i) / B.value i := by
  rw [eq_div_iff (B.value_pos hi).ne', mul_comm]
  exact hu.coefficient (B.isEigenfunction i)

theorem Preferred.project (hu : Preferred g a u) (B : Eigenbasis g) (hN : 0 < N) :
    Preferred g (proj B N a) (proj B N u) :=
  ⟨hu.1.projection B N, (conservation B hN u 0).trans hu.2⟩

end ArchimedeanHeightPairing
