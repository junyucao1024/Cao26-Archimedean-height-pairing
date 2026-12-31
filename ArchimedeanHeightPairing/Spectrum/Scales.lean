module

public import ArchimedeanHeightPairing.Correlation.Fourier
import Mathlib.Tactic

/-!
# The two small-mode scales on a single fibre

A moment of size δ/√L gives a low coefficient of size O(δ√L)
after division by the eigenvalue. In the projected source no such
division occurs. Keep the constants independent of the fibre.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ContDiff Classical Manifold

namespace ArchimedeanHeightPairing

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Line M]
    [IsManifold 𝓘(ℂ, Line) ω M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
    {g : KahlerForm 1 M} {a b u v : M → ℝ} {B : Eigenbasis g} {K : Constants} {L δ : ℝ}

open Heat

namespace Estimates

variable [ConnectedSpace M]

theorem scales (h : Estimates B L K) (hu : Preferred g a u) (hδ : 0 < δ)
    (ha : ∀ i, 0 < i → i < K.N → Real.sqrt L * |pair g a (B.vec i)| < δ) (x : M) :
    |proj B K.N u x| ≤ (K.N * (2 * Real.pi / K.c * K.U)) * δ * Real.sqrt L ∧
    |proj B K.N a x| ≤ (K.N * K.U) * δ / Real.sqrt L := by
  have hc := K.lower
  have hl := h.pos
  have hs := Real.sqrt_pos.mpr hl
  have hm (i) (hi : i < K.N) : |pair g a (B.vec i)| ≤ δ / Real.sqrt L := by
    rcases i.eq_zero_or_pos with rfl | hj
    · rw [orth_zero B hu.1.degree,abs_zero]
      positivity
    exact (le_div_iff₀' hs).mpr (ha i hj hi).le
  have hv (i) (hi : i < K.N) :
      |pair g u (B.vec i)| ≤ (2 * Real.pi / K.c) * δ * Real.sqrt L := by
    rcases i.eq_zero_or_pos with rfl | hj
    · rw [orth_zero B hu.2,abs_zero]
      positivity
    have he := (h.bounds i hj).1
    rw [hu.1.fourier B hj,abs_div,abs_mul,abs_of_pos (B.value_pos hj),
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    calc
      _ ≤ 2 * Real.pi * (δ / Real.sqrt L) / (K.c / L) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hm i hi) (by positivity))
          (by positivity) he
      _ = _ := by field_simp; rw [Real.sq_sqrt hl.le]
  exact ⟨(proj_bound B h.modes hv x).trans_eq (by ring),
    (proj_bound B h.modes hm x).trans_eq (by ring)⟩

end Estimates

theorem pair_two_bounds (ha : Smooth 1 a) (hb : Smooth 1 b)
    {P Q : ℝ} (hp : 0 ≤ P) (h₁ : ∀ x, |a x| ≤ P) (h₂ : ∀ x, |b x| ≤ Q) :
    |pair g a b| ≤ g.volume.real univ * Q * P := by
  rw [Spectral.pair_comm g]
  exact (pair_bound g hb.continuous ha.continuous h₁).trans
    (mul_le_mul_of_nonneg_right (mass_le g hb.continuous h₂) hp)

end ArchimedeanHeightPairing
