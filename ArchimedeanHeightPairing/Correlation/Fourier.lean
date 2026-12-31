module

public import ArchimedeanHeightPairing.Spectrum.Low
import Mathlib.Tactic

/-!
# Pairing the low part against a second datum

The two moments each carry a factor 1/√L. The inverse eigenvalue
costs L. The zero mode vanishes by the mean-zero normalization.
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


namespace Estimates

variable [ConnectedSpace M] {K : Constants} {L δ : ℝ}

theorem low_product (h : Estimates B L K) (hu : Preferred g a u) (hb : Smooth 1 b)
    (hδ : 0 < δ)
    (ha : ∀ i, 0 < i → i < K.N → Real.sqrt L * |pair g a (B.vec i)| < δ)
    (hc : ∀ i, 0 < i → i < K.N → Real.sqrt L * |pair g b (B.vec i)| < 1) :
    |pair g (proj B K.N u) b| ≤ K.N * (2 * Real.pi * δ / K.c) := by
  have hk := K.lower
  have hl := h.pos
  rw [proj_pair B _ _ hb]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range K.N, (2 * Real.pi * δ / K.c) := by
      apply Finset.sum_le_sum
      intro j hj
      have hn := Finset.mem_range.mp hj
      rcases j.eq_zero_or_pos with rfl | hj'
      · rw [orth_zero B hu.2, zero_mul, abs_zero]
        positivity
      have hprod := mul_le_mul (ha j hj' hn).le (hc j hj' hn).le
        (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) hδ.le
      rw [mul_mul_mul_comm, Real.mul_self_sqrt hl.le, mul_one] at hprod
      have hlower := (h.bounds j hj').1
      rw [hu.1.fourier B hj', pair_comm g (B.vec j), abs_mul, abs_div, abs_mul,
        abs_of_pos (B.value_pos hj'), abs_of_pos (by positivity : 0 < 2 * Real.pi),
        div_mul_eq_mul_div, mul_assoc]
      calc
        _ ≤ 2 * Real.pi * (δ / L) / (K.c / L) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
            ((le_div_iff₀' hl).mpr hprod) (by positivity)) (by positivity) hlower
        _ = _ := by field_simp
    _ = _ := by simp

end Estimates
end ArchimedeanHeightPairing
