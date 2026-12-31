module

public import ArchimedeanHeightPairing.Correlation.Tail
import Mathlib.Tactic

/-!
# The matrix of the model functions against an eigenbasis

Columns are indexed starting at zero. The column at zero is retained
for the trace argument even though it does not occur in the solution
of the Poisson equation with zero average.
-/

public section
noncomputable section

open Set Filter MeasureTheory ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open scoped Topology Manifold ContDiff

namespace ArchimedeanHeightPairing

variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace Line M]
    [IsManifold 𝓘(ℂ, Line) ω M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
    {g : KahlerForm 1 M} {a b u v : M → ℝ} {N i : ℕ} {B : Eigenbasis g}

open Heat

namespace Correlation

variable {f : ι → M → ℝ} {ε γ : ℝ}

structure Tests (g : KahlerForm 1 M) (f : ι → M → ℝ) (ε : ℝ) : Prop where
  smooth : ∀ k, Smooth 1 (f k)
  orth : ∀ k l, k ≠ l → pair g (f k) (f l) = 0
  mass : ∀ k, |pair g (f k) (f k) - 1| ≤ ε
  energy : ∀ k, dirichlet g (f k) ≤ ε
  small : ε ≤ 1

@[expose] def column (B : Eigenbasis g) (f : ι → M → ℝ) (j : ℕ) (k : ι) :=
  pair g (f k) (B.vec j)

variable [Fintype ι]

@[expose] def residual (B : Eigenbasis g) (f : ι → M → ℝ) (j : ℕ) :=
  B.vec j - combine f (column B f j)

omit [BorelSpace M] in
theorem decomposition (B : Eigenbasis g) (f : ι → M → ℝ) (j : ℕ) (x : M) :
    B.vec j x = (∑ k, column B f j k * f k x) + residual B f j x := by
  rw [residual, Pi.sub_apply, combine_apply, add_sub_cancel]

namespace Tests

variable (h : Tests g f ε) (B : Eigenbasis g)
include h

omit [Fintype ι] [BorelSpace M] in
theorem norm_le (k : ι) : pair g (f k) (f k) ≤ 2 := by
  linarith [(abs_le.mp (h.mass k)).2, h.small]

omit [Fintype ι] in
theorem square (j : ℕ) (k : ι) : column B f j k ^ 2 ≤ 2 :=
  (coeff_sq B (h.smooth k) j).trans (h.norm_le _)

omit [Fintype ι] in
theorem bounded (j : ℕ) (k : ι) : |column B f j k| < 2 := by
  nlinarith [h.square B j k, sq_abs (column B f j k)]

omit [BorelSpace M] in
theorem remainder_smooth (j : ℕ) : Smooth 1 (residual B f j) :=
  (B.smooth _).sub (smooth_combine h.smooth _)

theorem mixed (j : ℕ) :
    pair g (combine f (column B f j)) (B.vec j) = ∑ k, column B f j k ^ 2 := by
  rw [pair_combine g h.smooth (B.smooth _)]
  simp only [column, sq]

theorem diagonal (a : ι → ℝ) :
    pair g (combine f a) (combine f a) = ∑ k, a k ^ 2 * pair g (f k) (f k) := by
  rw [pair_combine g h.smooth (smooth_combine h.smooth a)]
  apply Finset.sum_congr rfl
  intro k _
  rw [Spectral.pair_comm g (f k), pair_combine g h.smooth (h.smooth k), Finset.sum_eq_single k]
  · ring
  · intro l _ hl
    rw [h.orth l k hl, mul_zero]
  simp

theorem identity (j : ℕ) :
    pair g (residual B f j) (residual B f j) =
      1 - (∑ k, column B f j k ^ 2) +
        ∑ k, column B f j k ^ 2 * (pair g (f k) (f k) - 1) := by
  have hu := (B.smooth j).continuous
  have hv := (smooth_combine h.smooth (column B f j)).continuous
  rw [residual, pair_sub g hu hv (hu.sub hv), pair_neg_second g hu hu hv,
    pair_neg_second g hv hu hv, Spectral.pair_comm g (B.vec j) (combine _ _), h.mixed B,
    h.diagonal, B.orth, ite_eq_left (rfl : j = j)]
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
  ring

theorem l2_column (j : ℕ) : pair g (residual B f j) (residual B f j) ≤
    1 - (∑ k, column B f j k ^ 2) + Fintype.card ι * (2 * ε) := by
  rw [h.identity B]
  apply add_le_add_right
  calc
    _ ≤ ∑ _k : ι, 2 * ε := by
      apply Finset.sum_le_sum
      intro k _
      have h₁ := (le_abs_self _).trans (h.mass k)
      have h₂ := (abs_nonneg _).trans (h.mass k)
      exact (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (h.square B j k) h₂)
    _ = _ := by simp

theorem combination_energy (j : ℕ) : dirichlet g (combine f (column B f j)) ≤
    Fintype.card ι * (Fintype.card ι * (2 * ε)) := by
  refine (Dirichlet.sum g (fun k => (h.smooth k).smul (column B f j k))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _k : ι, 2 * ε := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [Dirichlet.scale g (h.smooth k)]
      exact mul_le_mul (h.square B j k) (h.energy k) (Dirichlet.nonneg g _) zero_le_two
    _ = _ := by simp

theorem remainder_energy (j : ℕ) : dirichlet g (residual B f j) ≤
    B.value j + Fintype.card ι * (Fintype.card ι * (2 * ε)) := by
  have hu := B.smooth j
  have hv := smooth_combine h.smooth (column B f j)
  rw [residual, Dirichlet.sub g hu hv, Dirichlet.eq g hu, green g hu hv, B.equation,
    pair_smul_right, pair_smul_left, B.orth, ite_eq_left (rfl : j = j),
    Spectral.pair_comm g (B.vec j) (combine _ _), h.mixed B]
  have hp : 0 ≤ ∑ k, column B f j k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith [mul_nonneg (B.nonneg j) hp, h.combination_energy B j]

end Tests
end Correlation
end ArchimedeanHeightPairing
