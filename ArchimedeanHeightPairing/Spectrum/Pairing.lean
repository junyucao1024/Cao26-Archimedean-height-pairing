module

public import ArchimedeanHeightPairing.Spectrum.Test
import Mathlib.Tactic

/-!
# Passing to a central test in the pairing

The two errors in the high-frequency integral have different origins.
They measure the defect of the test and the projection of the datum.
The estimate for the general case also works for a test with logarithmic
growth if its curvature error decays one order faster.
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
variable {K : Constants} {L R T A : ℝ}

namespace Constants

@[expose] def total (K : Constants) (A : ℝ) := K.general A + K.H * A

@[expose] def pairing (K : Constants) (A R T : ℝ) :=
  K.V * K.improved T * K.sourceError R + (T * (K.H * A) + K.V * T * K.sourceError R)

end Constants

namespace Estimates

variable (h : Estimates B L K) [ConnectedSpace M]
include h

/-- The weak central limit required in §4, before taking the limit in the
ordinary fibre integral of the test. -/
theorem high_pairing (hu : Preferred g a u) (hv : Preferred g b v)
    {w z : M → ℝ} (hw : TestAt g L a R w) (hz : TestAt g L b T z)
    (hr : 0 ≤ R) (hA : 0 ≤ A) (ha : ∀ x, |a x| ≤ A) :
    |pair g (tailPart B K.N u) b - pair g z a| ≤
      (T * (K.H * A) + K.V * T * K.sourceError R) / L := by
  obtain ⟨hb, d, hd, herr⟩ := hz
  have hp := proj_smooth B K.N a
  have htail := hu.1.remainder B K.N
  have he : pair g (tailPart B K.N u) b - pair g z a =
      pair g (b - d) (tailPart B K.N u) - pair g z (proj B K.N a) := by
    rw [pair_sub g hv.1.datum.continuous hd.datum.continuous htail.1.continuous,
      pair_comm g d, htail.symmetry hd, show tailPart B K.N a = a - proj B K.N a from rfl,
      pair_neg_second g hd.1.continuous hu.1.datum.continuous hp.continuous,
      pair_comm g b]
    ring
  rw [he]
  have h1 := pair_bound g (hv.1.datum.continuous.sub hd.datum.continuous) htail.1.continuous
    (h.high hu A ha)
  have h2 := pair_bound g hd.1.continuous hp.continuous (h.proj_small hu hw hr)
  have hm : mass g z ≤ K.V * T := h.volume ▸ mass_le g hd.1.continuous hb
  apply (abs_sub _ _).trans
  apply (add_le_add h1 h2).trans
  exact (add_le_add (mul_le_mul_of_nonneg_right herr (mul_nonneg K.high.le hA))
    (mul_le_mul_of_nonneg_right hm (div_nonneg (K.sourceError_nonneg hr) h.pos.le))).trans_eq
    (by ring)

theorem compare_pairing (hu : Preferred g a u) (hv : Preferred g b v)
    {w z : M → ℝ} (hw : TestAt g L a R w) (hz : TestAt g L b T z)
    (hr : 0 ≤ R) (ht : 0 ≤ T) (hA : 0 ≤ A) (ha : ∀ x, |a x| ≤ A) :
    |pair g u b - pair g z a| ≤ K.pairing A R T / L := by
  have he : pair g u b - pair g z a = pair g (proj B K.N u) b +
      (pair g (tailPart B K.N u) b - pair g z a) := by
    rw [tailPart, pair_sub g hu.1.1.continuous (proj_smooth B _ u).continuous
      hv.1.datum.continuous]
    ring
  rw [he, Constants.pairing, add_div]
  exact (abs_add_le _ _).trans (add_le_add (h.low_pairing hu hv hw hz hr ht)
    (h.high_pairing hu hv hw hz hr hA ha))

theorem total_bound (hu : Preferred g a u) (hl : 1 ≤ L)
    (hA : 0 ≤ A) (ha : ∀ x, |a x| ≤ A) (x : M) :
    |u x| ≤ K.total A * L := by
  have he : proj B K.N u x + tailPart B K.N u x = u x := by simp [tailPart]
  rw [← he, Constants.total, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h.low_le hu ha x)
    ((h.high hu A ha x).trans (le_mul_of_one_le_right (mul_nonneg K.high.le hA) hl)))

/-- A test of arbitrary size can instead use a second-order error in
mass. This is useful after a modification with exceptional curves. -/
theorem compare_second (hu : Preferred g a u) (hb : Smooth 1 b)
    {d z : M → ℝ} (hd : Potential g d z) (hl : 1 ≤ L)
    (hA : 0 ≤ A) (ha : ∀ x, |a x| ≤ A) (herr : mass g (b - d) ≤ R / L ^ 2) :
    |pair g u b - pair g z a| ≤ R * K.total A / L := by
  rw [← hu.1.symmetry hd, ← pair_neg_second g hu.1.1.continuous hb.continuous
    hd.datum.continuous, pair_comm g u]
  have hmul := h.total_bound hu hl hA ha
  have hgt := (abs_nonneg _).trans (hmul (Classical.arbitrary M))
  exact (pair_bound g (hb.continuous.sub hd.datum.continuous) hu.1.1.continuous hmul).trans
    ((mul_le_mul_of_nonneg_right herr hgt).trans_eq (by have := h.pos; field_simp))

end Estimates
end ArchimedeanHeightPairing
