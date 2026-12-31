module

public import ArchimedeanHeightPairing.Spectrum.Low
import Mathlib.Tactic

/-!
# Testing both spectral bands against forms of degree zero

For a smooth test v on the nearby curve set b' ω = −ddᶜv. Bound the
error b − b' by total variation. This permits the test to come from
the normalization, where the pulled-back metric can degenerate.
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
variable {K : Constants} {L R T : ℝ}

/-- A bounded potential whose curvature approximates the given form
in total variation at the inverse logarithmic scale. -/
@[expose] def TestAt (g : KahlerForm 1 M) (L : ℝ) (a : M → ℝ) (R : ℝ) (v : M → ℝ) : Prop :=
  (∀ x, |v x| ≤ R) ∧ ∃ b, Potential g b v ∧ mass g (a - b) ≤ R / L

omit [BorelSpace M] in
theorem TestAt.smooth (hv : TestAt g L a R v) : Smooth 1 v := hv.2.choose_spec.1.1

namespace Constants

@[expose] def modeError (K : Constants) (R : ℝ) :=
  K.C * (K.V * R * K.U) / (2 * Real.pi) + R * K.U

@[expose] def sourceError (K : Constants) (R : ℝ) := K.projection (K.modeError R)

theorem sourceError_nonneg (K : Constants) (hR : 0 ≤ R) : 0 ≤ K.sourceError R := by
  have := K.wave
  have := K.upper
  have := K.volume
  unfold sourceError projection modeError
  positivity

theorem improved_nonneg (K : Constants) (hR : 0 ≤ R) : 0 ≤ K.improved R := by
  have := K.wave
  have := K.lower
  have := K.volume
  unfold improved projection cost
  positivity

end Constants

namespace Estimates

variable (h : Estimates B L K)
include h

theorem small_moment (ha : Smooth 1 a) (hv : TestAt g L a R v)
    (hi : 0 < i) (hi' : i < K.N) :
    |pair g a (B.vec i)| ≤ K.modeError R / L := by
  obtain ⟨hb, b, he, hr⟩ := hv
  have hmode := (B.smooth i).continuous
  have hw := K.wave
  have hm : mass g v ≤ K.V * R := h.volume ▸ mass_le g he.1.continuous hb
  have hd := (pair_bound g (ha.continuous.sub he.datum.continuous) hmode
    (h.modes _ hi')).trans (mul_le_mul_of_nonneg_right hr hw.le)
  rw [pair_sub g ha.continuous he.datum.continuous hmode] at hd
  have hp := (pair_bound g he.1.continuous hmode (h.modes _ hi')).trans
    (mul_le_mul_of_nonneg_right hm hw.le)
  have hf : |pair g b (B.vec i)| ≤ K.C / L * (K.V * R * K.U) / (2 * Real.pi) := by
    rw [le_div_iff₀ (by positivity), mul_comm, ← abs_of_pos
      (by positivity : 0 < 2 * Real.pi), ← abs_mul, ← he.coefficient (B.isEigenfunction i),
      abs_mul, abs_of_nonneg (B.nonneg i)]
    exact mul_le_mul ((h.bounds i hi).2 hi') hp (abs_nonneg _)
      (div_nonneg K.upper.le h.pos.le)
  calc
    _ ≤ |pair g b (B.vec i)| + |pair g a (B.vec i) - pair g b (B.vec i)| := by
      simpa only [add_sub_cancel] using abs_add_le (pair g b (B.vec i))
        (pair g a (B.vec i) - pair g b (B.vec i))
    _ ≤ _ := (add_le_add hf hd).trans_eq (by unfold Constants.modeError; ring)

variable [ConnectedSpace M]

theorem proj_small (hu : Preferred g a u) (hv : TestAt g L a R v)
    (hr : 0 ≤ R) (x : M) : |proj B K.N a x| ≤ K.sourceError R / L := by
  have hf (i : ℕ) (hi : i < K.N) : |pair g a (B.vec i)| ≤ K.modeError R / L := by
    rcases i.eq_zero_or_pos with hi0 | hi0
    · rw [hi0, orth_zero B hu.1.degree, abs_zero]
      have := K.wave
      have := K.upper
      have := K.volume
      have := h.pos
      unfold Constants.modeError
      positivity
    exact h.small_moment hu.1.datum hv hi0 hi
  exact (proj_bound B h.modes hf x).trans_eq (by
    unfold Constants.sourceError Constants.projection; ring)

theorem proj_improved (hu : Preferred g a u) (hv : TestAt g L a R v)
    (hr : 0 ≤ R) (x : M) : |proj B K.N u x| ≤ K.improved R := by
  obtain ⟨hb, _, he, hm⟩ := hv
  exact h.low_improved hu he hr hb hm x

/-- The low pairing tends to zero. The argument uses the extra inverse
logarithm on the Laplacian of the low projection of the first potential. -/
theorem low_pairing (hu : Preferred g a u) (hv : Preferred g b v)
    {w z : M → ℝ} (hw : TestAt g L a R w) (hz : TestAt g L b T z) (hr : 0 ≤ R) (ht : 0 ≤ T) :
    |pair g (proj B K.N u) b| ≤ K.V * K.improved T * K.sourceError R / L := by
  have he : pair g (proj B K.N u) b = pair g (proj B K.N v) (proj B K.N a) := by
    rw [(hu.1.projection B K.N).symmetry hv.1, pair_comm g v,
      proj_pair B K.N a hv.1.1, pair_comm g (proj _ _ v), proj_pair _ _ _ (proj_smooth _ _ _)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [pair_comm g _ (proj _ _ v), proj, evolve_mode _ _ _ (Finset.mem_range.mp hi),
      coeff, mul_zero, Real.exp_zero, one_mul, pair_comm g v]
  rw [he, div_eq_mul_one_div (K.V * K.improved T * K.sourceError R)]
  have hm : mass g (proj B K.N v) ≤ K.V * K.improved T :=
    h.volume ▸ mass_le g (proj_smooth _ _ _).continuous (h.proj_improved hv hz ht)
  exact (pair_bound g (proj_smooth _ _ _).continuous (proj_smooth _ _ _).continuous
    (h.proj_small hu hw hr)).trans ((mul_le_mul_of_nonneg_right hm
      (div_nonneg (K.sourceError_nonneg hr) h.pos.le)).trans_eq (by ring))

end Estimates

end ArchimedeanHeightPairing
