module

public import ArchimedeanHeightPairing.Correlation.Mixture
import Mathlib.Tactic

/-!
# The Fourier coefficient of a form and the rescaled remainder

The componentwise Poisson equation detects weak harmonic limits by
duality. Its error has small total variation, which is enough because
the small eigenfunctions are uniformly bounded. In particular the
scaled remainder is tested against arbitrary smooth forms, even ones
with nonzero component averages.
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

variable [Fintype ι] {K : Constants} {L T : ℝ} {c : ι → ℝ}

@[expose] def leading (B : Eigenbasis g) (f : ι → M → ℝ) (c : ι → ℝ) (j : ℕ) :=
  ∑ k, column B f j k * c k

theorem leading_eq (B : Eigenbasis g) (h : ∀ k, Smooth 1 (f k)) (c : ι → ℝ) (j : ℕ) :
    leading B f c j = pair g (combine f c) (B.vec j) := by
  rw [pair_combine g h (B.smooth j)]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem split (B : Eigenbasis g) (h : ∀ k, Smooth 1 (f k)) (ha : Smooth 1 a) (j : ℕ) :
    pair g a (B.vec j) =
      leading B f (fun k => pair g (f k) a) j + pair g (residual B f j) a := by
  rw [residual, pair_sub g (B.smooth j).continuous (smooth_combine h _).continuous ha.continuous,
    pair_combine g h ha, leading, add_sub_cancel, Spectral.pair_comm]

theorem detail (h : Estimates B L K) (ht : TestAt g L b T u)
    (hf : ∀ k, Smooth 1 (f k)) (ha : Smooth 1 a) (hb : Smooth 1 b)
    (he : mass g (a - b - combine f c) ≤ 1 / L) (hi : 0 < i) (hi' : i < K.N) :
    |pair g a (B.vec i) - leading B f c i| ≤ (K.modeError T + K.U) / L := by
  have hc := (smooth_combine hf c).continuous
  have hw := (B.smooth i).continuous
  have hr := pair_bound g (u := B.vec i) (a := a - b - combine f c)
    ((ha.continuous.sub hb.continuous).sub hc) hw (h.modes i hi')
  rw [pair_sub g (u := a - b) (ha.continuous.sub hb.continuous) hc hw,
    pair_sub g ha.continuous hb.continuous hw] at hr
  rw [leading_eq B hf, add_div, show K.U / L = 1 / L * K.U by ring]
  have h₁ := h.small_moment hb ht hi hi'
  have h₂ := hr.trans (mul_le_mul_of_nonneg_right he K.wave.le)
  refine (abs_add_le (pair g b (B.vec i)) (pair g a (B.vec i) - pair g b (B.vec i) -
    pair g (combine f c) (B.vec i))).trans (add_le_add h₁ h₂) |>.trans' ?_
  exact le_of_eq (by ring_nf)

theorem model_sum (B : Eigenbasis g) (h : Tests g f ε)
    (he : ∀ k, |pair g (f k) a - c k| ≤ 1 / L) (j : ℕ) :
    |leading B f (fun k => pair g (f k) a) j - leading B f c j| ≤
      (Fintype.card ι : ℝ) * (2 / L) := by
  rw [leading, leading, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _k : ι, 2 / L := by
      apply Finset.sum_le_sum
      intro k _
      rw [← mul_sub, abs_mul]
      exact (mul_le_mul (h.bounded B j k).le (he k) (abs_nonneg _) zero_le_two).trans_eq
        (by ring)
    _ = _ := by simp

theorem residual_test (B : Eigenbasis g) (h : Tests g f ε)
    (ha : Smooth 1 a) (he : ∀ k, |pair g (f k) a - c k| ≤ 1 / L)
    (ht : |pair g a (B.vec i) - leading B f c i| ≤ T / L) :
    |pair g (residual B f i) a| ≤ (T + Fintype.card ι * 2) / L := by
  have hm := model_sum B h he i
  rw [split B h.smooth ha] at ht
  rw [abs_le, add_div, mul_div_assoc]
  rw [abs_le] at ht hm
  constructor <;> linarith

end Correlation
end ArchimedeanHeightPairing
