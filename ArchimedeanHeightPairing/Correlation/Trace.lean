module

public import ArchimedeanHeightPairing.Correlation.Columns
import Mathlib.Tactic

/-!
# From row estimates to column estimates

The deficit of each row is controlled by the spectral gap. The two
index sets have the same cardinality, hence the two sums of deficits
agree. We sum the squared norms before discarding other columns.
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

@[expose] def loss (N : ℕ) (γ : ℝ) := N * (1 + γ⁻¹) + N * (N * 2 : ℝ)

namespace Tests

variable (h : Tests g f ε) (B : Eigenbasis g) (hγ : 0 < γ) (hg : γ ≤ B.value N)
include h hγ hg

theorem row (k : ι) :
    1 - ∑ j ∈ Finset.range N, column B f j k ^ 2 ≤ ε + ε / γ := by
  have ht := (tail_gap B hγ hg (h.smooth k)).trans
    (div_le_div_of_nonneg_right (h.energy k) hγ.le)
  rw [tail_identity B N (h.smooth k)] at ht
  unfold column
  linarith [(abs_le.mp (h.mass k)).1]

variable [Fintype ι] (he : N = Fintype.card ι)
include he

theorem trace :
    ∑ j ∈ Finset.range N, pair g (residual B f j) (residual B f j) ≤ loss N γ * ε := by
  have hr : ∑ k, (1 - ∑ j ∈ Finset.range N, column B f j k ^ 2) ≤
      ∑ _k : ι, (ε + ε / γ) :=
    Finset.sum_le_sum fun k _ => h.row B hγ hg k
  rw [Finset.sum_sub_distrib, Finset.sum_comm] at hr
  refine (Finset.sum_le_sum (s := Finset.range N) (fun j _ => h.l2_column B j)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_range, Finset.card_univ, ← he,
    mul_one] at hr ⊢
  unfold loss
  simp only [div_eq_mul_inv] at hr
  linarith only [hr]

theorem l2 {j : ℕ} (hj : j < N) :
    pair g (residual B f j) (residual B f j) ≤ loss N γ * ε :=
  (Finset.single_le_sum (f := fun i => pair g (residual B f i) (residual B f i))
    (fun _ _ => positive g _) (Finset.mem_range.mpr hj)).trans (h.trace B hγ hg he)

end Tests
end Correlation
end ArchimedeanHeightPairing
