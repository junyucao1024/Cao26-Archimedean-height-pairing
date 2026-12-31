module

public import ArchimedeanHeightPairing.Spectrum.Scales
public import ArchimedeanHeightPairing.Residual.Uniform
public import ArchimedeanHeightPairing.Spectrum.Family
import Mathlib.Tactic

/-!
# Uniform small-o estimates from the correlations

Use central compactness for the rescaled remainders.
For a reduced central fibre the cutoff is the number of components.
The same rescaled moment tends to zero for every positive low mode.
The mixed estimate supplies the source error for the high equation
and the unscaled preferred potential for the integration by parts.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ArchimedeanHeightPairing.FibreAnalysis ArchimedeanHeightPairing.FibreAnalysis.Spectral
open ArchimedeanHeightPairing.LocalGeometry ArchimedeanHeightPairing.LocalGeometry.Snc ArchimedeanHeightPairing.LocalGeometry.TestFunction
open scoped Topology ContDiff Classical Manifold

namespace ArchimedeanHeightPairing.Resolution.Family.Modes

variable {E X B Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace Y] [ChartedSpace B Y]
    {D : Degeneration E X 1} {s : ℂ}
    {R : Resolution B Y D 0}
    [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {α β : Form E X} {A : Branches B R.π} {U : R.Family α} {V : R.Family β} (P : U.Modes)

variable [T2Space Y] [IsManifold 𝓘(ℂ, B) ω Y] [FiniteDimensional ℂ B]
    [SecondCountableTopology Y] [SecondCountableTopology X]

open Branches

variable (hr : Reduced D) (hz : A.deg (R.ambient α) = 0)
include hr hz

theorem small_modes {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[≠] (0:ℂ), ∀ x,
      |P.low s x| ≤ ε * Real.sqrt (logLength s) ∧
      |P.source s x| ≤ ε / Real.sqrt (logLength s) := by
  obtain ⟨K,hn,hK⟩ := uniform_estimates D
  let C := K.N * (2 * Real.pi / K.c * K.U)
  let T := K.N * K.U
  have : (0:ℝ) < K.N := Nat.cast_pos.mpr K.count
  have := K.wave
  have := K.lower
  have hc : 0 < C := by unfold C; positivity
  have ht : 0 < T := by unfold T; positivity
  let δ := ε / (C+T)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : (C+T)*δ = ε := mul_div_cancel₀ _ (by positivity)
  filter_upwards [admissible_near R.inside,A.scaled_moment_central hr hz hd,
    eventually_nhdsWithin_of_eventually_nhds
      (ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1/2))] with s hs ha ht' x
  obtain ⟨G,W,he,he'⟩ := P.spectrum s hs
  let := G.atlas
  let := G.manifold
  let := G.compact
  let := G.connected
  have hv : ‖s + (0:ℂ)‖ ≤ 1/2 := by rw [add_zero]; exact (mem_ball_zero_iff.mp ht').le
  have hk := hK _ hs.2.1 hv G W
  rw [show logLength (s+0) = logLength s by rw [add_zero]] at hk
  obtain ⟨h₁,h₂⟩ := hk.scales (U.preferred s hs G) hd
    (fun j hj hj' => ha G W j hj (by rwa [← count_reduced hr,← hn])) x
  rw [he,he',← hn]
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (show C*δ ≤ ε by nlinarith)
    (Real.sqrt_nonneg _)),h₂.trans
    (div_le_div_of_nonneg_right (show T*δ ≤ ε by nlinarith) (Real.sqrt_nonneg _))⟩

include P in
theorem small_preferred {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[≠] (0:ℂ), ∀ x, |U.u s x| ≤ ε * Real.sqrt (logLength s) := by
  obtain ⟨C,_,hh⟩ := P.high_bound
  have he := half_pos hε
  filter_upwards [P.small_modes hr hz he, hh, (Real.tendsto_sqrt_atTop.comp tendsto_logLength).eventually
    (eventually_gt_atTop (C/(ε/2)))] with s hs hc hl x
  have hm : C ≤ ε/2 * Real.sqrt (logLength s) := ((div_lt_iff₀' he).mp hl).le
  have heq : U.u s x = P.low s x + P.high s x := by simp [high]
  rw [heq]
  exact (abs_add_le _ _).trans ((add_le_add (hs x).1 ((hc x).trans hm)).trans_eq (by ring))

theorem source_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[≠] (0:ℂ), ∀ x, |P.source s x| < ε := by
  filter_upwards [P.small_modes hr hz hε,
    (Real.tendsto_sqrt_atTop.comp tendsto_logLength).eventually
      (eventually_gt_atTop 1)] with s hs hl x
  exact (hs x).2.trans_lt (div_lt_self hε hl)

end ArchimedeanHeightPairing.Resolution.Family.Modes
