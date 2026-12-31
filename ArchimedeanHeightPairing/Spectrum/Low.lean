module

public import ArchimedeanHeightPairing.Spectrum.Uniform
import Mathlib.Tactic

/-!
# Low coefficients and the small eigenvalue scale

The spectral identity gives the logarithmic bound for general data.
If the datum is close in mass to the curvature of a bounded function,
test the difference against a small eigenfunction before dividing by its
eigenvalue. The error costs a single power of the logarithmic length.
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

variable {K : Constants} {L R T U : ℝ}

theorem mass_le (g : KahlerForm 1 M) (ha : Continuous a) (hb : ∀ x, |a x| ≤ R) :
    mass g a ≤ g.volume.real univ * R := by
  have h := integral_mono (Poisson.integrable g ha.abs) (integrable_const R) hb
  simpa only [mass, integral_const, smul_eq_mul] using h

theorem pair_bound (g : KahlerForm 1 M) (ha : Continuous a) (hu : Continuous u)
    (hb : ∀ x, |u x| ≤ U) : |pair g a u| ≤ mass g a * U := by
  rw [pair, mass, ← integral_mul_const]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono (Poisson.integrable g (ha.mul hu).abs)
    ((Poisson.integrable g ha.abs).mul_const U)
  intro x
  change |a x * u x| ≤ _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)

theorem pair_neg_second (g : KahlerForm 1 M) (ha : Continuous a) (hu : Continuous u)
    (hv : Continuous v) : pair g a (u - v) = pair g a u - pair g a v := by
  rw [pair_comm g a, pair_sub g hu hv ha, pair_comm g u, pair_comm g v]

namespace Constants

@[expose] def cost (K : Constants) (R : ℝ) := 2 * Real.pi * (R * K.U) / K.c
@[expose] def projection (K : Constants) (R : ℝ) := K.N * (R * K.U)
@[expose] def general (K : Constants) (R : ℝ) := K.projection (K.cost (K.V * R))
@[expose] def improved (K : Constants) (R : ℝ) :=
  K.projection (K.V * R * K.U + K.cost R)

end Constants

open Constants

namespace Estimates

variable (h : Estimates B L K)
include h

theorem coefficient_le (hu : Potential g a u) (hi : 0 < i) (hi' : i < K.N)
    (hR : mass g a ≤ R) : |pair g u (B.vec i)| ≤ K.cost R * L := by
  have hp := div_pos K.lower h.pos
  have hq := (h.bounds i hi).1
  have hw := K.wave
  rw [eq_div_iff (hp.trans_le hq).ne' |>.mpr (show pair g u (B.vec i) * B.value i =
    2 * Real.pi * pair g a (B.vec i) from (mul_comm _ _).trans (hu.coefficient (B.isEigenfunction i))),
    abs_div, abs_mul, abs_of_pos (hp.trans_le hq), abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have hc := (pair_bound g hu.datum.continuous (B.smooth i).continuous
    (h.modes i hi')).trans (mul_le_mul_of_nonneg_right hR hw.le)
  calc
    _ ≤ 2 * Real.pi * (R * K.U) / (K.c / L) :=
      div_le_div₀ (mul_nonneg (by positivity) ((abs_nonneg _).trans hc))
        (mul_le_mul_of_nonneg_left hc (by positivity)) hp hq
    _ = _ := by rw [div_div_eq_mul_div, cost, div_mul_eq_mul_div]

theorem coefficient_comparison (hu : Potential g a u) (hv : Potential g b v)
    (hi : 0 < i) (hi' : i < K.N) (herr : mass g (a - b) ≤ T) :
    |pair g u (B.vec i) - pair g v (B.vec i)| ≤ K.cost T * L := by
  rw [← pair_sub g hu.1.continuous hv.1.continuous (B.smooth i).continuous]
  exact h.coefficient_le (hu.sub hv) hi hi' herr

variable [ConnectedSpace M]

theorem low_le (hu : Preferred g a u) (hR : ∀ x, |a x| ≤ R) (x : M) :
    |proj B K.N u x| ≤ K.general R * L := by
  have hm : mass g a ≤ K.V * R := h.volume ▸ mass_le g hu.1.datum.continuous hR
  have hr := (mass_nonneg g _).trans hm
  have hc := K.lower
  have hw := K.wave
  have hl := h.pos
  have hh (i : ℕ) (hi : i < K.N) : |pair g u (B.vec i)| ≤ K.cost (K.V * R) * L := by
    rcases i.eq_zero_or_pos with hi0 | hi0
    · rw [hi0, orth_zero B hu.2, abs_zero]
      unfold cost
      positivity
    exact h.coefficient_le hu.1 hi0 hi hm
  exact (proj_bound B h.modes hh x).trans_eq (by unfold general projection; ring)

theorem low_improved (hu : Preferred g a u) (hv : Potential g b v) (hR : 0 ≤ R)
    (hb : ∀ x, |v x| ≤ R) (herr : mass g (a - b) ≤ R / L) (x : M) :
    |proj B K.N u x| ≤ K.improved R := by
  have hc := K.lower
  have hw := K.wave
  have hV := K.volume
  apply proj_bound B h.modes
  intro i hi
  rcases i.eq_zero_or_pos with hi0 | hi0
  · rw [hi0, orth_zero B hu.2, abs_zero]
    unfold cost
    positivity
  have hd := h.coefficient_comparison hu.1 hv hi0 hi herr
  rw [show K.cost (R / L) * L = K.cost R by
    unfold cost; have := h.pos; field_simp] at hd
  have hm : mass g v ≤ K.V * R := h.volume ▸ mass_le g hv.1.continuous hb
  have hf := (pair_bound g hv.1.continuous (B.smooth i).continuous
    (h.modes i hi)).trans (mul_le_mul_of_nonneg_right hm hw.le)
  exact (abs_le.mpr ⟨by linarith [(abs_le.mp hd).1, (abs_le.mp hf).1],
    by linarith [(abs_le.mp hd).2, (abs_le.mp hf).2]⟩)

end Estimates

end ArchimedeanHeightPairing
