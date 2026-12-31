module

public import ArchimedeanHeightPairing.Pairing.Neutral
import Mathlib.Tactic

/-!
# The finite part of the height

First take the limit after division by log |s|². For a neutral form this
uses just the growth estimate for the preferred potential. The residual
J has weighted degree zero. Applying the scaled limit to J itself then
removes the last error in the unscaled limit. This second application
allows exceptional components of zero area on the original surface.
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

open ArchimedeanHeightPairing.FibreAnalysis.Spectral ArchimedeanHeightPairing.LocalGeometry.Snc

namespace Resolution

variable {R : Resolution B Y D t} {F J : DiscForm Y}
    [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X] {α β : Form E X}

open ArchimedeanHeightPairing.Branches

variable {A : Branches B R.π} [T2Space Y] [IsManifold 𝓘(ℂ, B) ω Y]
    [FiniteDimensional ℂ B] [SecondCountableTopology Y]

namespace Family

variable {U : R.Family α}

omit [T2Space Y] [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B]
  [SecondCountableTopology Y] in
theorem Growth.rapid (hu : U.Growth) (hF : ∀ y, DiscForm.SmoothAt B F y)
    (h : Rapid (R.mass F)) : Rapid (U.test F) := by
  obtain ⟨C, _, hc⟩ := hu
  apply (h.length.const_mul C).mono
  filter_upwards [hc, admissible_near R.inside] with s hs hs'
  exact (U.bound hs' hF hs).trans_eq (by ring)

include A in
theorem Growth.second (hu : U.Growth) (hF : ∀ y, DiscForm.SmoothAt B F y) :
    Tendsto (fun s => U.test F s / ell s / ell s) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  obtain ⟨C, _, hc⟩ := hu
  have hi := tendsto_inv_atTop_zero.comp tendsto_logLength
  have h := (((A.absolute hF).tendsto.mul_const (C / 4)).mul hi)
  rw [mul_zero] at h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [hc, admissible_near R.inside, tendsto_logLength.eventually
    (eventually_gt_atTop 0)] with s hs hs' hl
  rw [Real.norm_eq_abs, abs_div, abs_div, ell_abs hl.le]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (U.bound hs' hF hs)
    (by positivity)) (by positivity)).trans_eq ?_
  dsimp
  field_simp
  ring

theorem Growth.neutral_scaled (hu : U.Growth) (N : Neutral A F) :
    Tendsto (fun s => U.test F s / ell s) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  have hh := (hu.rapid N.error_smooth N.error_rapid).tendsto
  have ht := (N.integral_limit (R.ambient_smooth α))
  have he := (hh.add ht).mul (tendsto_inv_atBot_zero.comp ell_tendsto)
  have h := he.sub (hu.second (A := A) N.second)
  rw [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [N.compare U] with s hs
  dsimp
  rw [hs]
  ring

variable (U) in
theorem vertical_eq (a : A.Index → ℝ) :
    U.test (A.divisor a).γ =ᶠ[𝓝[≠] (0 : ℂ)] R.integral (R.ambient α) (A.divisor a).L.H := by
  filter_upwards [admissible_near R.inside, (A.divisor a).potential] with s hs hp
  obtain ⟨G⟩ := D.metric hs.2.1 hs.2.2
  let := G.atlas
  let := G.manifold
  let := G.compact
  rw [U.pair_eq hs G, Resolution.integral, vol_eq hs G]
  exact (U.preferred s hs G).1.symmetry (hp G)

variable (U) in
theorem split (A : Branches B R.π) (hF : ∀ y, DiscForm.SmoothAt B F y) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), U.test F s = U.test (A.corrected F) s +
      R.integral (R.ambient α) (A.divisor (A.correction F)).L.H s := by
  filter_upwards [admissible_near R.inside, U.vertical_eq (A.correction F)] with s hs he
  rw [corrected, U.test_sub hs hF (A.divisor _).smooth, he, sub_add_cancel]

theorem Growth.scaled (hu : U.Growth) (hF : ∀ y, DiscForm.SmoothAt B F y)
    (hz : A.total (A.deg F) = 0) :
    Tendsto (fun s => U.test F s / ell s) (𝓝[≠] (0 : ℂ)) (𝓝 (A.coefficient F (R.ambient α))) := by
  obtain ⟨N⟩ := neutral_exists (A.smooth_corrected hF) (A.neutral hF hz)
  have h := (hu.neutral_scaled N).add
    (A.divisor_expansion (A.correction F) (R.ambient_smooth α)).scaled
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [U.split A hF] with s hs
  rw [hs, add_div]

theorem Growth.neutral_limit (hu : U.Growth) (N : Neutral A F) :
    Tendsto (U.test F) (𝓝[≠] (0 : ℂ))
      (𝓝 (A.value (R.ambient α) false N.v - A.coefficient N.J (R.ambient α))) := by
  have he := (hu.rapid N.error_smooth N.error_rapid).tendsto
  have h := he.add ((N.integral_limit (R.ambient_smooth α)).sub (hu.scaled N.second N.second_zero))
  rw [zero_add] at h
  exact h.congr' ((N.compare U).mono fun _ he => he.symm)

theorem Growth.finite_part (hu : U.Growth) (hF : ∀ y, DiscForm.SmoothAt B F y)
    (hz : A.total (A.deg F) = 0) :
    ∃ b, Tendsto (fun s => U.test F s - A.coefficient F (R.ambient α) * ell s)
      (𝓝[≠] (0 : ℂ)) (𝓝 b) := by
  obtain ⟨N⟩ := neutral_exists (A.smooth_corrected hF) (A.neutral hF hz)
  obtain ⟨b, hb⟩ := A.divisor_expansion (A.correction F) (R.ambient_smooth α)
  refine ⟨_, ((hu.neutral_limit N).add hb.tendsto).congr' ?_⟩
  filter_upwards [U.split A hF] with s hs
  rw [hs, coefficient]
  ring

theorem Growth.both_neutral (hu : U.Growth) (N : Neutral A F) (hz : A.deg (R.ambient α) = 0) :
    Tendsto (U.test F) (𝓝[≠] (0 : ℂ)) (𝓝 (A.value (R.ambient α) false N.v)) := by
  have h := hu.neutral_limit N
  rwa [A.coefficient_zero (Or.inr hz), sub_zero] at h

end Family
end Resolution
end ArchimedeanHeightPairing
